import Rules.Driver

/-! JSON 驱动与单步语义。逻辑序列不含句柄。所有输入都从实际正规形解码。 -/
namespace Rule.Driver
open Lean Machine Protocol Space.Cost
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

theorem dispatched {p s n} (h : normalize p s = .ok (some n)) (l : Label) :
    dispatch p s l (some n) = step p s l := by rw [step,h]; rfl

theorem successors_page {p s n} (h : normalize p s = .ok (some n)) (off len : Nat) :
    (n.page off len).map (fun l => dispatch p s l (some n)) =
      (((n.labels.map (step p s)).drop off).take len) := by
  simp only [dispatched h,page_exact,List.map_take,List.map_drop]

theorem pages_join (n : Normal) (off a b : Nat) :
    n.page off a ++ n.page (off+a) b = n.page off (a+b) := by
  simp only [Normal.page,← List.map_append,Space.Domain.page_join]

theorem push_exact {p s j t} (run : pushWire p s j = .ok t) :
    ∃ n l, normalize p s.state = .ok (some n) ∧ parseLabel n j = .ok l ∧
      step p s.state l = .ok t.state ∧ t.labels = s.labels.push j ∧ t.config = s.config := by
  unfold pushWire at run
  obtain ⟨n,hn,run⟩ := ok_bind run
  obtain ⟨l,parse,run⟩ := ok_bind run
  obtain ⟨u,done,eq⟩ := ok_bind run
  cases eq
  rw [requireNormal] at hn
  obtain ⟨v,h,norm⟩ := ok_bind hn
  cases v <;> cases norm
  exact ⟨n,l,h,parse,(dispatched h l) ▸ done,rfl,rfl⟩

def submit (p : Program) (t : Session) (j : Json) (fill : Bool) : Result Session :=
  if fill && sameWire j (toJson Wire.auto) then .error s!"{t.state.log.length} 只接受选择或抽取"
  else (pushWire p t j).mapError fun e => s!"{t.state.log.length} {e}"

def ready (p : Program) (t : Session) (fill : Bool) := if fill then advance p t else Except.ok t

theorem run_nil (p s fill) : run p s [] fill = ready p s fill := by
  cases fill
  · rfl
  · cases h : advance p s <;> simp [run,ready,h,Bind.bind,Except.bind,pure,Except.pure]

theorem run_cons (p s j js fill) :
    run p s (j::js) fill = (ready p s fill).bind fun t =>
      (submit p t j fill).bind fun u => run p u js fill := by
  cases fill
  · simp only [run,ready,submit,Bool.false_and,Bool.false_eq_true,if_false,List.forIn_cons]
    cases h : pushWire p s j <;> simp [h,Bind.bind,Except.bind,pure,Except.pure,Except.mapError] <;> rfl
  · simp only [run,ready,submit,Bool.true_and,if_true,List.forIn_cons]
    cases h : advance p s with
    | error e => rfl
    | ok t =>
      by_cases auto : (sameWire j (toJson Wire.auto)) = true
      · simp [auto,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
      · cases h' : pushWire p t j with
        | error e => simp [auto,h',Bind.bind,Except.bind,pure,Except.pure] <;> rfl
        | ok u =>
          cases h'' : advance p u <;> simp [auto,h',h'',Bind.bind,Except.bind,pure,Except.pure,Except.mapError] <;> rfl
end Rule.Driver
