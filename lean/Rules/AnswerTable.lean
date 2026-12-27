import Rules.ProgressForce
import Rules.ProgressFrame
import Rules.AgreeKeep
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress

def qLib := after program.library "G9.余题"
def keyList (s : Snapshot) := eval qLib s [] (expr "G9.题键")
def fixed := ["m","roster","extra.t","extra.copy"]
def roots := ["G9.题键","F2.f₀","F2.复制"]
def scene (s : State) (pt : Nat) := restrict program.schema pt (snapshot s)
def table (s : State) := keyList (scene s 91)
def solved (s : State) := Invariant.items s.now "answered"
def remaining (q a : List V) := q.filter fun x => !a.contains x
def available (s : State) := ∃ t q, table s = .ok (.many .seq t q) ∧ remaining q (solved s) ≠ []
def countLeft (s : State) :=
  match table s with
  | .ok (.many .seq _ qs) => (remaining qs (solved s)).length
  | _ => 0

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

theorem key_seal : sealedReads qLib fixed roots = true := by decide +kernel
theorem key_fixed {s t} (eq : EqualOn s t fixed) : keyList s = keyList t :=
  frame_eval eq qLib key_seal _ _ (by decide +kernel)

def access (pt : Nat) := ("answered"::"eligible"::fixed).all fun k =>
    (grant program.schema pt .now k).isSome

theorem readable : [90,91,92].all access = true := by decide +kernel

theorem look {pt k} (s : State) (time : pt ∈ [90,91,92])
    (h : k ∈ "answered"::"eligible"::fixed) :
    (scene s pt).now.lookup k = s.now.lookup k := by
  have has := List.all_eq_true.mp (List.all_eq_true.mp readable pt time) k h
  obtain ⟨_,grant⟩ := Option.isSome_iff_exists.mp has
  exact visible_lookup grant _

theorem key_move {pt s t} (time : pt ∈ [90,91,92]) (eq : ∀ k ∈ fixed, s.now.lookup k = t.now.lookup k) :
    keyList (scene s pt) = table t := by
  refine key_fixed (fun k hk => ?_)
  rw [look s time (by simp [hk]),look t (by decide : 91 ∈ [90,91,92]) (by simp [hk]),eq k hk]

theorem held {s pt} (full : Complete program.schema (snapshot s)) (time : pt ∈ [90,91,92]) :
    (scene s pt).now.lookup "answered" = some (.many .seq questionT (solved s)) := by
  have g : grant program.schema 91 .now "answered" = some (seqT questionT) := by decide +kernel
  obtain ⟨d,h,ty⟩ := permission g
  obtain ⟨z,k,l⟩ := full.1 _ _ h
  change Ty.many .seq questionT = d.ty at ty
  rw [← ty] at l
  obtain ⟨_,rfl,_⟩ := typed_many l
  rw [look s time (by simp)]
  change s.now.lookup _ = _ at k
  simp [solved,Invariant.items,k]

theorem unit_eq (lib : Library) (s : Snapshot) (env : Row) (k : String) :
    eval lib s env (expr k) = eval lib s [] (expr k) := by
  rw [expr,eval.eq_9,eval.eq_9,E.b,eval.eq_1,eval.eq_1]

theorem keep_eval {lib s env name src t p t' xs} {filt : V → Bool}
    (input : eval lib s env src = .ok (.many .seq t' xs))
    (term : ∀ x prev, eval lib s ((name,x)::("累计." ++ name,prev)::env) p = .ok (.b (filt x))) :
    eval lib s env (keep name src t p) = .ok (.many .seq t (xs.filter filt)) := by
  let take := fun x => if filt x then [x] else []
  have eq : xs.filter filt = xs.flatMap take := by
    clear input
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases z : filt a <;> simp [List.filter_cons,z,take,ih]
  rw [eq,keep]
  refine flat_rows (encode := id) (a := t') (xs := xs) (by simpa using input) ?_
  intro x hx prev
  rw [eval.eq_6,id,term]
  cases h : filt x
  · refine ⟨t,?_⟩
    simp [E.empty,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,take,h]
  · refine ⟨x.ty,?_⟩
    simp [E.one,v,eval.eq_2,eval.eq_4,Bind.bind,Except.bind,List.lookup_cons,need,take,h]
    rfl

theorem open_eq {s env t q a}
    (keys : keyList s = .ok (.many .seq t q))
    (done : s.now.lookup "answered" = some (.many .seq questionT a)) :
    eval qLib s env openQuestions = .ok (.many .seq questionT (remaining q a)) := by
  unfold openQuestions remaining
  refine keep_eval ((unit_eq _ _ _ _).trans keys) ?_
  intro x prev
  have copy := @field_now qLib s (("题键",x)::("累计.题键",prev)::env) "answered" _ done
  simp [answered,no,E.has,eval.eq_4,eval.eq_5,copy,v,eval.eq_2,List.lookup_cons,need,
    Unary.apply,Binary.apply,Bind.bind,Except.bind]

theorem open_inv {s env a out}
    (done : s.now.lookup "answered" = some (.many .seq questionT a))
    (run : eval qLib s env openQuestions = .ok out) :
    ∃ t q, keyList s = .ok (.many .seq t q) ∧ out = .many .seq questionT (remaining q a) := by
  have test := run
  unfold openQuestions keep at test
  obtain ⟨t,q,_,keys,_⟩ := flat_trace test
  rw [unit_eq] at keys
  exact ⟨t,q,keys,Except.ok.inj (run.symm.trans (open_eq keys done))⟩

end Rule.Finale.Answers
