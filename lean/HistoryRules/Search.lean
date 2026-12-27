import HistoryRules.Certificate

/-! 有界窗口的递归及可续分割。每个子问题保留自己的 w 和完整续算前沿。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental
variable {a : Audience} {h : String} {b : Nat}

structure Reply (a : Audience) where
  value : Judgment
  jobs : Forest a

structure Correct (h : String) (x : Incremental.Node a) (b : Nat) (z : Reply a) : Prop where
  valid : Valid a h x.state b z.value
  future : ∀ q v k, covered q v k z.jobs ↔ covers q v k (.hold x b)

def keep (x : Incremental.Node a) (b : Nat) (r : Judgment) : Reply a :=
  ⟨r,[.hold x b]⟩

theorem keep_ok (x : Incremental.Node a) (r : Judgment) (ok : Valid a h x.state b r) :
    Correct h x b (keep x b r) :=
  ⟨ok,fun _ _ _ => by simp [keep,covered]⟩

/-- 仅在真实分支上汇总，遍历到的观察错误保留首个。 -/
def combine (p : Plan) (h : String) (x : Incremental.Node a) (parts : List (Reply a)) :
    Reply a :=
  let z := base x.view h
  let fields := compact (viewFields ++ p.fields x.state ++ parts.flatMap (·.value.reads))
  let err := z.error <|> parts.findSome? (·.value.error)
  let counts := parts.foldl (fun n y => n.add y.value.counts) ({expanded := 1} : Counts)
  ⟨⟨z.hit || parts.any (·.value.hit), fields, err, counts⟩,
    .seen x.item :: parts.flatMap (·.jobs)⟩

theorem combine_ok (p : Plan) (x : Incremental.Node a)
    (f : State → Reply a) (ok : ∀ u, Correct h (node a x.w u) b (f u)) :
    Correct h x (b+1) (combine p h x ((children Round.program x.state).map f)) := by
  constructor
  · intro ks sub t rel d
    change compact (viewFields ++ p.fields x.state ++ ((children Round.program x.state).map f).flatMap (·.value.reads)) ⊆ ks at sub
    have vf : viewFields ⊆ ks := fun _ m =>
      sub (mem_compact.mpr (List.mem_append_left _ (List.mem_append_left _ m)))
    have sf : p.fields x.state ⊆ ks := fun _ m =>
      sub (mem_compact.mpr (List.mem_append_left _ (List.mem_append_right _ m)))
    have small : ∀ u ∈ children Round.program x.state, (f u).value.reads ⊆ ks := by
      intro u m k hk
      apply sub
      rw [mem_compact]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      exact ⟨f u,List.mem_map_of_mem m,hk⟩
    simp only [combine, Bool.or_eq_true,base_iff,x.valid,related_view _ d rel vf,possible_next,
      List.any_eq_true,List.mem_map]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,⟨u,m,rfl⟩,yes⟩
      obtain ⟨v,n,rv⟩ := p.forward sf rel m
      exact ⟨v,n,((ok u).valid ks (small u m) v rv d).mp yes⟩
    · rintro ⟨v,n,yes⟩
      obtain ⟨u,m,rv⟩ := p.backward sf rel n
      exact ⟨f u,⟨u,m,rfl⟩,((ok u).valid ks (small u m) v rv d).mpr yes⟩
  · intro q v k
    have cons : ∀ (j : Job a) js, covered q v k (j::js) ↔
        covers q v k j ∨ covered q v k js := by
      intros; simp [covered,or_and_right,exists_or]
    rw [Incremental.split]
    simp only [combine,cons,List.flatMap_map,Function.comp_def,covered_flat,
      fun u => (ok u).future q v k]
    rfl

/-- 展开的内部节点留 seen，B2 的末层批保留整份原始 hold。 -/
def walk (p : Plan) (h : String) (x : Incremental.Node a) : Nat → Reply a
  | 0 => keep x 0 (base x.view h)
  | b+1 =>
    if (base x.view h).hit then keep x (b+1) (base x.view h)
    else match b with
      | 0 => keep x 1 (atLast p x h)
      | i+1 => combine p h x ((children Round.program x.state).map fun u =>
          walk p h (node a x.w u) (i+1))

theorem walk_ok (p : Plan) (h : String) (x : Incremental.Node a) (b : Nat) :
    Correct h x b (walk p h x b) := by
  induction b generalizing x with
  | zero => rw [walk]; exact keep_ok _ _ (base_zero x h)
  | succ b ih =>
    cases b <;> rw [walk] <;> split
    · exact keep_ok _ _ (base_yes x h _ ‹_›)
    · exact keep_ok _ _ (last_valid p x h)
    · exact keep_ok _ _ (base_yes x h _ ‹_›)
    · exact combine_ok p x _ (fun u => ih (node a x.w u))

def reportError (z : Reply a) (err : String) : Reply a :=
  {z with value := {z.value with error := some err}}

end HistoryRules
