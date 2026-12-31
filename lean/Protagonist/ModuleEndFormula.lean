import Protagonist.ModuleEndActual
import Protagonist.ModuleRuleFold

/-! 在原库的真实 G9.轮末依据中，非空正好来自逐条判定或死者身份。
    不以已有失败标志代替本轮重新求值，不把两个开关合并成同一来源。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin
set_option maxRecDepth 23000
set_option maxHeartbeats 2400000

def yHere := get (f "roundRule") (f "y")
def selectedHere := (Flow.grantOne yHere).cat (f "x")
def judged := Round.endReason (v "判定项")
def winnersHere := keep "判定项" selectedHere ruleT judged
def lostRole := (klist "身份" ["亲友","巫师","爱丽丝"]).has (Deal.current (v "亡者"))
def lost := keep "亡者" (f "dead") cardT lostRole
def rulesText := collect "判定条" winnersHere Casting.textT (Deal.text (v "判定条"))
def goneText :=
  let a := v "亡者"
  collect "亡者" lost Casting.textT (Round.join (Deal.text a)
    (Round.join (txt "/") (Deal.text (Deal.current a))))
def judgements := Progress.after Round.program.library "G9.轮末依据"

theorem reason_link : Linked Round.program.library "G9.轮末依据" "_单位" Round.reasons :=
  ⟨_,_,rfl,rfl,rfl⟩

theorem rule_free : SameBatch.avoids ("累计." ++ "判定项") judged = true := by decide +kernel
theorem dead_free : SameBatch.avoids ("累计." ++ "亡者") lostRole = true := by decide +kernel

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

theorem AtEnd.reason_run (h : AtEnd root a e u env raw old) :
    ∃ x, Rule.eval judgements (view 80 u) unitEnv Round.reasons = .ok x ∧
      (hasCause u env ↔ NonEmpty x) := by
  obtain ⟨_,_,_,_,_,reply,_,_,_⟩ := cat_decode (a:=Delta.friends) (b:=reasons) h.eval h.sent
  have seen : ∃ b, Rule.eval Round.program.library (view 80 u) env
      (empty Round.causes) = .ok (.b b) := by
    rcases or_cond reply with c|c <;> exact ⟨_,c.1⟩
  obtain ⟨b,see⟩ := seen
  have first := see
  rw [empty,E.eq,E.size,Rule.eval.eq_5,Rule.eval.eq_4] at first
  obtain ⟨_,inner,last⟩ := ok_bind first
  obtain ⟨x,rawValue,len⟩ := ok_bind inner
  rw [Round.causes,unit_call reason_link] at rawValue
  refine ⟨x,rawValue,?_⟩
  cases x <;> try contradiction
  rename_i k ty xs
  cases len
  rw [hasCause,see,nonempty_many]
  rw [E.n,Rule.eval.eq_1] at last
  cases last
  simp

theorem rule_pair {snap out}
    (run : eval judgements snap unitEnv Round.reasons = .ok out) :
    ∃ x y, eval judgements snap unitEnv winnersHere = .ok x ∧
      eval judgements snap unitEnv lost = .ok y ∧
      (NonEmpty out ↔ NonEmpty x ∨ NonEmpty y) := by
  change eval _ _ _ (rulesText.cat goneText) = _ at run
  have raw := run
  rw [E.cat,eval.eq_5] at raw
  obtain ⟨l,left,h⟩ := ok_bind raw
  obtain ⟨r,right,_⟩ := ok_bind h
  obtain ⟨_,_,one,first⟩ := collected (name:="判定条") (by decide) left
  obtain ⟨_,_,two,last⟩ := collected (name:="亡者") (by decide) right
  exact ⟨_,_,one,two,by rw [cat_nonempty left right run,first,last,nonempty_many,nonempty_many]⟩

end Joint.ModuleSupport.Delta
