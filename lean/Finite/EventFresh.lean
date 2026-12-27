import Finite.EventInvariant

/-! 来源号从原始历史长度与全部已用号之后分配。多来源可一次占用超过
    一个日志号，故单以历史长度作起点会重号。 -/
namespace Rule.Source
open Casting Death Space.Safety Space.Cost

def next (start x : Nat) := if start ≤ x then x + 1 else start
def fresh (used : List Nat) (n : Nat) := used.foldl next n
def issued (used : List Nat) (n count : Nat) := (List.range count).map (fresh used n + ·)
def numbers (xs : List Nat) := V.many .seq .nat (xs.map V.n)

theorem lower (used : List Nat) (n : Nat) : n ≤ fresh used n := by
  induction used generalizing n with
  | nil => exact Nat.le_refl _
  | cons k xs ih =>
    refine Nat.le_trans ?_ (ih (next n k))
    unfold next
    split <;> omega

theorem above (used : List Nat) (n i : Nat) (mem : i ∈ used) : i < fresh used n := by
  induction used generalizing n with
  | nil => contradiction
  | cons k xs ih =>
    rcases List.mem_cons.mp mem with rfl | member
    · refine Nat.lt_of_lt_of_le ?_ (lower xs (next n i))
      unfold next
      split <;> omega
    · exact ih _ member

theorem block (used : List Nat) (n width : Nat) :
    (issued used n width).length = width ∧ (issued used n width).Nodup ∧
      ∀ i ∈ issued used n width, i ≥ n ∧ i ∉ used := by
  refine ⟨by simp [issued],?_,?_⟩
  · exact List.nodup_range.map (fresh used n + ·) (fun _ _ ne e => ne (Nat.add_left_cancel e))
  · intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    constructor
    · exact Nat.le_trans (lower used n) (Nat.le_add_right ..)
    · intro dup
      have := above _ n _ dup
      omega

theorem block_nodup {used : List Nat} (n width : Nat) (ok : (used.map V.n).Nodup) :
    ((issued used n width).map V.n ++ used.map V.n).Nodup := by
  obtain ⟨_,distinct,fresh⟩ := block used n width
  apply List.pairwise_append.mpr
  refine ⟨distinct.map V.n (fun _ _ ne h => ne (V.n.inj h)),ok,?_⟩
  intro a ha b hb eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  exact (fresh i hi).2 ((V.n.inj eq).symm ▸ hj)

def Frozen (s : Snapshot) (used : List Nat) (n : Nat) : Prop :=
  s.now.lookup "used" = some (numbers used) ∧
  ∃ t xs, readAt s .past "loop" = .ok (.many .seq t xs) ∧ xs.length = n

private def nextExpr :=
  E.cond (le (v "待发号") (v "已用号")) (Deal.inc (v "已用号")) (v "待发号")

private theorem next_step (lib : Library) (s : Snapshot) (env : Row) (start x : Nat) :
    eval lib s (("已用号",.n x)::("待发号",.n start)::env) nextExpr = .ok (.n (next start x)) := by
  have guard : eval lib s (("已用号",.n x)::("待发号",.n start)::env)
      (le (v "待发号") (v "已用号")) = .ok (.b (decide (start ≤ x))) := by
    simp only [v,le,eval]
    rfl
  rw [nextExpr,eval_cond guard]
  by_cases h : start ≤ x <;> simp only [h,next,decide_true,decide_false,Bool.false_eq_true,
    if_true,if_false,v,Deal.inc,E.n,eval] <;> rfl

private theorem next_all (lib : Library) (s : Snapshot) (env : Row) (used : List Nat) (n : Nat) :
    (used.map V.n).foldlM (fun a x => eval lib s (("已用号",x)::("待发号",a)::env)
      nextExpr) (.n n) = .ok (.n (fresh used n)) := by
  induction used generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldlM_cons,next_step]
    exact ih _

theorem time_exact {s : Snapshot} {used : List Nat} {n : Nat} (data : Frozen s used n)
    (lib : Library) (env : Row) :
    eval lib s env (E.field .past "loop").size = .ok (.n n) := by
  obtain ⟨t,xs,e,rfl⟩ := data.2
  exact eval_at_un .len (show eval lib s env (.field .past "loop") = .ok (.many .seq t xs)
    by rw [eval];exact e)

theorem fresh_exact {s : Snapshot} {used : List Nat} {n : Nat} (data : Frozen s used n)
    (lib : Library) (env : Row) : eval lib s env Stock.nowId = .ok (.n (fresh used n)) := by
  have old : eval lib s env (f "used") = .ok (numbers used) := by
    rw [f,eval,readAt,data.1];rfl
  unfold numbers at old
  rw [Stock.nowId,eval_at_fold old (time_exact data _ _)]
  exact next_all _ _ _ _ _

private theorem len_mapM {α : Type} {f : α → Result V} {xs : List α} {ys : List V}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨q,eq,h⟩ := ok_bind h
    cases h
    exact congrArg Nat.succ (ih eq)

theorem past_length {s : Snapshot} {k : String} {t : Ty} {xs : List V}
    (h : readAt s .past k = .ok (.many .seq t xs)) : xs.length = s.past.length := by
  rw [readAt] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,eq,h⟩ := ok_bind h
  cases h
  exact len_mapM eq

theorem decodeNats {xs : List V} (ok : Elements xs .nat) : ∃ nums : List Nat, xs = nums.map V.n := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨i,rfl⟩ := typed_nat (ok x (by simp))
    obtain ⟨ns,rfl⟩ := ih (fun x h => ok x (by simp [h]))
    exact ⟨i::ns,rfl⟩

theorem available {σ pt s} (complete : Complete σ s)
    (old : grant σ pt .now "used" = some (.many .seq .nat))
    (dates : grant σ pt .past "loop" = some (.many .seq .nat)) :
    ∃ used, s.now.lookup "used" = some (numbers used) ∧ Frozen (restrict σ pt s) used s.past.length := by
  obtain ⟨v,eq,ok⟩ := complete_reads complete pt _ _ _ old
  obtain ⟨xs,rfl,valid⟩ := typed_many ok
  obtain ⟨used,rfl⟩ := decodeNats valid
  have look : (restrict σ pt s).now.lookup "used" = some (numbers used) := need_hit eq
  obtain ⟨v,r,h⟩ := complete_reads complete pt _ _ _ dates
  obtain ⟨ys,rfl,_⟩ := typed_many h
  refine ⟨used,(visible_lookup old s.now).symm.trans look,look,.nat,ys,r,?_⟩
  rw [past_length r]
  exact List.length_map _

theorem issued_exact {s : Snapshot} {used : List Nat} {n : Nat} (data : Frozen s used n)
    {lib : Library} {env : Row} {src : E} {width : Nat} (name : String)
    (distinct : name ≠ "累计." ++ name)
    (size : eval lib s env src = .ok (.n width)) :
    eval lib s env (collect name (.un .range src) .nat (.bin .add Stock.nowId (v name))) =
    .ok (numbers (issued used n width)) := by
  have domain : eval lib s env (.un .range src) =
      .ok (.many .seq .nat ((List.range width).map V.n)) := eval_at_un .range size
  rw [numbers,issued,List.map_map]
  apply Event.collect_exact _ _ _ V.n _ distinct _ domain
  intro i _ pre
  let ctx := (name,V.n i)::("累计." ++ name,V.many .seq .nat pre)::env
  have arg : eval lib s ctx (v name) = .ok (.n i) := by simp [ctx,v,eval,need]
  exact eval_at_bin .add (fresh_exact data _ _) arg

theorem event_ids {s : Snapshot} {used : List Nat} {n : Nat} (data : Frozen s used n)
    {xs : List V} (tracks : s.now.lookup "eventTracks" = some (.many .seq Event.planT xs))
    (lib : Library) (env : Row) :
    eval lib s env Event.ids = .ok (numbers (issued used n xs.length)) := by
  have count : eval lib s env Event.tracks.size = .ok (.n xs.length) := by
    rw [E.size,eval,Event.tracks,f,eval,readAt,tracks];rfl
  exact issued_exact data "来源序" (by decide) count

theorem dusk_ids {s : Snapshot} {used : List Nat} {n : Nat} (data : Frozen s used n)
    {lib : Library} {env : Row} {xs : List V} {t : Ty} {src : E}
    (parts : eval lib s env src = .ok (.many .seq t xs)) :
    eval lib s env (Dusk.sourceIds src) = .ok (numbers (issued used n xs.length)) :=
  issued_exact data "项序" (by decide) (eval_at_un .len parts)

theorem batch_used {s : Snapshot} {used : List Nat} {n width : Nat} (data : Frozen s used n)
    (pre : s.now.lookup "sources" = some (numbers (issued used n width)))
    (ok : (used.map V.n).Nodup) (lib : Library) (env : Row) :
    ∃ xs, eval lib s env ((f "sources").cat (f "used")) = .ok (.many .seq .nat xs) ∧
      xs.Nodup ∧ xs.length = width + used.length := by
  refine ⟨(issued used n width).map V.n ++ used.map V.n,?_,block_nodup n _ ok,?_⟩
  · simp only [E.cat,f,eval,readAt,pre,data.1]; rfl
  · simp [issued]

end Rule.Source
