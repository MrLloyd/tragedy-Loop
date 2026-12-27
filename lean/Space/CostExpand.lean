import Space.CostMachine
namespace Rule.Space.Cost
open Rule.Machine

abbrev Fault := Nat × String

def automatic : Label := ⟨.auto,[]⟩

def autoPending (ins : Option Normal) := ins.any fun n => n.mode == .auto

def explicitInputs (ls : List Label) := ls.filter (fun l => l.mode != .auto)

/-- 证明字段在编译后擦除。保存实际标签序列及终点，不按计步器中止。 -/
structure Expansion (p : Program) (s : State) (inputs : List Label) where
  state : State
  labels : List Label
  exactReplay : replay p s labels = .ok state
  explicit : explicitInputs labels = inputs
  ready : ∃ ins, normalize p state = .ok ins ∧ autoPending ins = false

def Expansion.cons {p s l u xs} (edge : step p s l = .ok u) (run : Expansion p u xs) :
    Expansion p s (if l.mode == .auto then xs else l::xs) :=
  ⟨run.state,l::run.labels,
    by simp [replay,edge,Except.bind,run.exactReplay],
    by cases h : l.mode <;> simp [explicitInputs,h] at * <;> simp [← run.explicit,explicitInputs],
    run.ready⟩

/-- 从当前位置开始执行所有自动步。遇到外部输入时恰消费一项。
    插入的标签总是 .auto []。 -/
def expandCertified (p : Program) (t : Table) (valid : certify p = .ok t)
    (s : State) (ls : List Label) : Except Fault (Expansion p s ls) :=
  match norm : normalize p s with
  | .error msg => .error (s.log.length,msg)
  | .ok ins =>
    if pending : autoPending ins then
      match edge : step p s automatic with
      | .error msg => .error (s.log.length,msg)
      | .ok u =>
        (expandCertified p t valid u ls).map fun r => Expansion.cons edge r
    else
      match ls with
      | [] => .ok ⟨s,[],rfl,rfl,⟨ins,norm,by simpa using pending⟩⟩
      | l::rest =>
        if unexpected : l.mode == .auto then .error (s.log.length,"只接受选择或抽取")
        else
          match edge : step p s l with
          | .error msg => .error (s.log.length,msg)
          | .ok u =>
            (expandCertified p t valid u rest).map fun r => by
              simpa only [if_neg unexpected] using Expansion.cons edge r
termination_by (ls.length,stateRank t s)
decreasing_by
  · exact Prod.Lex.right _ (machine_descent valid edge rfl)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

def expand (p : Program) (s : State) (inputs : List Label) : Except Fault (Expansion p s inputs) :=
  match h : certify p with
  | .error e => .error (s.log.length,e)
  | .ok t => expandCertified p t h s inputs

def advance (p : Program) (s : State) := expand p s []

theorem expand_exact {p s inputs run} (_h : expand p s inputs = .ok run) :
    replay p s run.labels = .ok run.state ∧ explicitInputs run.labels = inputs ∧
    (∃ ins, normalize p run.state = .ok ins ∧ autoPending ins = false) :=
  ⟨run.exactReplay,run.explicit,run.ready⟩

theorem advance_only_auto {p s run} (_h : advance p s = .ok run) :
    ∀ l ∈ run.labels, l.mode = .auto := by
  have inp := run.explicit
  simpa [explicitInputs,List.eq_nil_iff_forall_not_mem] using inp

end Rule.Space.Cost
