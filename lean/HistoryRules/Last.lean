import Inverse.Incremental

/-! 余额恰为一步时，只筛选直接后继。零步由调用者另行检查。
    临时记录仅供排除，命中与错误都要在正式成功边上核实。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse

structure LastResult where
  hit : Bool
  error : Option String
  pruned : Nat

namespace Last

private def preview (p : Program) (s : State) (n : Normal) (l : Label) : Result State := do
  let env := (← bindValues n.binding l.values) ++ n.env
  let (raw,updated) ← executePatch p s n env
  let post := restrict p.schema n.node.point updated
  let ms ← messages (← eval p.library post [("原消息",raw)] p.publish)
  return record s l ms updated.now s.pc

private theorem bound {α β : Type} {x : Result α} {k : α → Result β} {b : β}
    (h : x >>= k = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem preview_of_success {p s n l t} (run : execute p s n l = .ok t) :
    ∃ ms r pc, t = record s l ms r pc ∧
      preview p s n l = .ok (record s l ms r s.pc) := by
  unfold execute at run
  obtain ⟨args,hargs,run⟩ := bound run
  obtain ⟨⟨raw,updated⟩,patch,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨pc,_,run⟩ := bound run
  obtain ⟨published,pub,run⟩ := bound run
  obtain ⟨ms,msg,run⟩ := bound run
  cases run
  refine ⟨ms,updated.now,pc,rfl,?_⟩
  simp only [preview,hargs,patch,pub,msg,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem cursor_independent (a : Audience) (c : Json) (s : State) (l : Label)
    (ms : List Message) (r : Row) (u v : Control.Cursor) :
    observeHistory a c (record s l ms r u) = observeHistory a c (record s l ms r v) := by
  apply history_congr
  · intro i _
    have same : snapshot (record s l ms r u) = snapshot (record s l ms r v) := by
      simp only [snapshot,record,List.map_append,List.map_singleton]
    unfold Protocol.first
    rw [same]
  · intro i _
    rw [record_project,record_project]

private def reject (a : Audience) (h : String) (c : Json) (s : State)
    (n : Normal) (l : Label) : Bool :=
  match (preview Round.program s n l).bind (observeHistory a c) with
  | .ok v => v != h
  | .error _ => false

private theorem reject_safe {a h c s n l t} (rejected : reject a h c s n l = true)
    (run : execute Round.program s n l = .ok t) :
    ∃ v, observeHistory a c t = .ok v ∧ v ≠ h := by
  obtain ⟨ms,r,pc,rfl,eq⟩ := preview_of_success run
  unfold reject at rejected
  rw [eq,Except.bind,cursor_independent a c s l ms r s.pc pc] at rejected
  cases hx : observeHistory a c (record s l ms r pc) with
  | error => rw [hx] at rejected; contradiction
  | ok v =>
    rw [hx] at rejected
    exact ⟨v,rfl,bne_iff_ne.mp rejected⟩

private def one (a : Audience) (h : String) (c : Json) (s : State)
    (n : Normal) (l : Label) : LastResult :=
  if reject a h c s n l then ⟨false,none,1⟩
  else
    match execute Round.program s n l with
    | .error _ => ⟨false,none,0⟩
    | .ok t =>
      match observeHistory a c t with
      | .error e => ⟨false,some e,0⟩
      | .ok v => ⟨v == h,none,0⟩

private def merge (x y : LastResult) : LastResult :=
  ⟨x.hit || y.hit, x.error.orElse fun _ => y.error, x.pruned + y.pruned⟩

private def field (hit : Bool) (r : LastResult) :=
  if hit then r.hit else r.error.isSome

private def test (hit : Bool) (h : String) : Result String → Bool
  | .ok v => hit && v == h
  | .error _ => !hit

private theorem one_iff (a : Audience) (h : String) (c : Json) (s : State)
    (n : Normal) (l : Label) (hit : Bool) :
    field hit (one a h c s n l) = true ↔
    ∃ t, execute Round.program s n l = .ok t ∧ test hit h (observeHistory a c t) = true := by
  unfold one
  split
  next rejected =>
    cases e : execute Round.program s n l with
    | error => cases hit <;> simp [field]
    | ok t =>
      obtain ⟨v,view,ne⟩ := reject_safe rejected e
      cases hit <;> simp [field,test,view,ne]
  next =>
    cases e : execute Round.program s n l with
    | error => cases hit <;> simp [field]
    | ok t => cases v : observeHistory a c t <;> cases hit <;> simp [field,test,v]

private theorem merge_iff (hit : Bool) (x y : LastResult) :
    field hit (merge x y) = true ↔ field hit x = true ∨ field hit y = true := by
  cases hit <;> cases he : x.error <;> simp [merge,field,he,Option.orElse]

private theorem fold_iff (hit : Bool) (f : Label → LastResult) (xs : List Label) (r : LastResult) :
    field hit (xs.foldl (fun acc l => merge acc (f l)) r) = true ↔
    field hit r = true ∨ ∃ l ∈ xs, field hit (f l) = true := by
  induction xs generalizing r with
  | nil => simp
  | cons l xs ih =>
    rw [List.foldl_cons,ih,merge_iff]
    simp [or_assoc]

end Last

open Last

/-- 枚举原标签，记录首个实际观察错误，累计因发布不匹配而免查出口的标签数。 -/
def lastCheck (a : Audience) (h : String) (c : Json) (s : State) : LastResult :=
  match normalize Round.program s with
  | .ok (some n) => n.labels.foldl (fun acc l => merge acc (one a h c s n l)) ⟨false,none,0⟩
  | _ => ⟨false,none,0⟩

private theorem check_iff (a : Audience) (h : String) (c : Json) (s : State) (hit : Bool) :
    field hit (lastCheck a h c s) = true ↔
      ∃ t ∈ Inverse.children Round.program s, test hit h (observeHistory a c t) = true := by
  unfold lastCheck Inverse.children
  cases e : normalize Round.program s with
  | error => cases hit <;> simp [field]
  | ok result =>
    cases result with
    | none => cases hit <;> simp [field]
    | some n =>
      have empty : field hit ⟨false,none,0⟩ = false := by cases hit <;> rfl
      have ok (l : Label) (t : State) :
          (execute Round.program s n l).toOption = some t ↔ execute Round.program s n l = .ok t := by
        cases execute Round.program s n l <;> simp [Except.toOption]
      simp only [fold_iff,empty,Bool.false_eq_true,false_or,one_iff,List.mem_filterMap,ok]
      constructor
      · rintro ⟨l,m,t,run,view⟩
        exact ⟨t,⟨l,m,run⟩,view⟩
      · rintro ⟨t,⟨l,m,run⟩,view⟩
        exact ⟨l,m,t,run,view⟩

theorem lastCheck_iff (a : Audience) (h : String) (c : Json) (s : State) :
    (lastCheck a h c s).hit = true ↔
      ∃ t ∈ Inverse.children Round.program s, observeHistory a c t = .ok h := by
  rw [show (lastCheck a h c s).hit = field true (lastCheck a h c s) from rfl,check_iff]
  apply exists_congr
  intro t
  cases observeHistory a c t <;> simp [test]

theorem lastCheck_error_iff (a : Audience) (h : String) (c : Json) (s : State) :
    (lastCheck a h c s).error.isSome = true ↔
      ∃ t ∈ Inverse.children Round.program s, ∃ e, observeHistory a c t = .error e := by
  rw [show (lastCheck a h c s).error.isSome = field false (lastCheck a h c s) from rfl,check_iff]
  apply exists_congr
  intro t
  cases observeHistory a c t <;> simp [test]

end HistoryRules
