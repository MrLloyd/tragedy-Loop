import Protagonist.ModuleDeadFriends

/-! 80 号点先按死者顺序揭示亲友，再按轮末依据及已有请求决定失败。
    私下给主持人的原因不算第二份失败，主人公死亡与已有失败并存时
    仍保留独立轮末公告。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

def already := both ((f "demands").has Round.failure) (no Stock.loss)
def priorLoss (r : Row) :=
  let xs := Invariant.items r "demands"
  xs.contains (.key "文本" "失败") && !xs.contains (.key "文本" "主人公死亡")

def reasons := E.cond (empty Round.causes) Flow.silent
  ((Round.failureMsg (.b true) already).cat
    (Flow.grantOne (msg History.author "轮末失败依据" Round.causes)))
def failureWire : Message := ⟨who,"失败",[]⟩

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

def hasCause (u : State) (env : Row) :=
  Rule.eval Round.program.library (view 80 u) env (empty Round.causes) = .ok (.b false)

theorem read_prior (u : State) (full : Rule.Space.Safety.Covers Round.program.schema u.now)
    (env : Row) :
    eval Round.program.library (view 80 u) env already = .ok (.b (priorLoss u.now)) := by
  obtain ⟨_,read,typed⟩ := full "demands" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  have first : (view 80 u).now.lookup "demands" = some (.many .seq Casting.textT xs) :=
    (window (by rfl)).trans read
  rw [priorLoss,Invariant.items,read]
  refine and_eval ?_ ?_
  · rw [E.has,Round.failure,txt,E.key,eval.eq_5,field_now first,eval.eq_1];rfl
  · rw [no,Stock.loss,E.has,txt,E.key,eval.eq_4,eval.eq_5,field_now first,eval.eq_1];rfl

theorem hidden_reason {lib snap env v ms}
    (ok : eval lib snap env (Flow.grantOne (msg History.author "轮末失败依据" Round.causes)) = .ok v)
    (read : AsMessages v ms) : ∀ m ∈ ms, m.kind = "轮末失败依据" := by
  rw [Flow.grantOne,E.one,eval.eq_4] at ok
  obtain ⟨_,line,done⟩ := ok_bind ok
  obtain ⟨_,_,_,tag,rfl⟩ := Event.Routes.pair_run line
  obtain ⟨_,_,kind,_,rfl⟩ := Event.Routes.pair_run tag
  rw [txt,E.key,eval.eq_1] at kind
  cases kind
  cases done
  obtain ⟨_,_,_,eq,read⟩ := read
  cases eq
  intro m mem
  obtain ⟨_,_,⟨_,_,_,eq,member⟩,_⟩ := message_value read mem
  cases eq
  have eq := List.mem_singleton.mp member
  exact (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2

theorem failure_wire {lib snap env v ms flag}
    (before : eval lib snap env already = .ok (.b flag))
    (ok : eval lib snap env (Round.failureMsg (.b true) already) = .ok v)
    (read : messages v = .ok ms) : ms = if flag then [] else [failureWire] := by
  have test : eval lib snap env (both (.b true) (no already)) = .ok (.b (!flag)) :=
    and_eval true_eval (Death.eval_at_un .not before)
  rw [Round.failureMsg,Death.eval_cond test] at ok
  cases flag
  · change eval lib snap env (Finale.publicMsg "失败" Round.args0) = _ at ok
    simp only [Finale.publicMsg,Deal.msg,E.one,E.pair,Deal.seats,txt,E.key,Round.args0,E.empty,
      eval.eq_4,eval.eq_5,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Binary.apply,Unary.apply] at ok
    cases ok;cases read;rfl
  · change eval lib snap env Flow.silent = _ at ok
    rw [Flow.silent,E.empty,eval.eq_1] at ok
    cases ok;cases read;rfl

theorem reason_wire {v ms}
    (full : Rule.Space.Safety.Covers Round.program.schema u.now)
    (ok : eval Round.program.library (view 80 u) env reasons = .ok v)
    (read : AsMessages v ms) :
    (∀ m ∈ ms, m = failureWire ∨ m.kind = "轮末失败依据") ∧
      (failureWire ∈ ms ↔ hasCause u env ∧ priorLoss u.now = false) := by
  rcases or_cond ok with ⟨blank,none⟩|⟨cause,report⟩
  · rw [Flow.silent,E.empty,eval.eq_1] at none
    cases none
    obtain ⟨_,_,_,eq,read⟩ := read
    cases eq;cases read
    simp [hasCause,blank]
  · have use : messages v = .ok ms := by
      rw [E.cat,eval.eq_5] at report
      obtain ⟨a,first,rest⟩ := ok_bind report
      obtain ⟨b,_,done⟩ := ok_bind rest
      obtain ⟨_,_,_,eq,read⟩ := read
      have sequence : ∃ t xs, a = .many .seq t xs := by
        rcases or_cond first with ⟨_,hit⟩|⟨_,none⟩
        · rw [Finale.publicMsg,E.one,eval.eq_4] at hit
          obtain ⟨_,_,hit⟩ := ok_bind hit
          cases hit;exact ⟨_,_,rfl⟩
        · rw [Flow.silent,E.empty,eval.eq_1] at none
          cases none;exact ⟨_,_,rfl⟩
      obtain ⟨_,_,rfl⟩ := sequence
      cases b <;> try contradiction
      cases done;cases eq;exact read
    obtain ⟨_,_,_,priv,first,last,dec,wire,rfl⟩ := cat_decode report use
    have more := hidden_reason last wire
    rw [failure_wire (read_prior u full env) first dec]
    have absent : failureWire ∉ priv := fun m => (by decide : "失败" ≠ "轮末失败依据") (more _ m)
    have yes : hasCause u env := cause
    constructor
    · intro m mem
      rcases List.mem_append.mp mem with x|x
      · left
        split at x
        · contradiction
        · exact List.mem_singleton.mp x
      · exact .inr (more _ x)
    · cases priorLoss u.now <;> simp [absent,yes]

end Joint.ModuleSupport.Delta
