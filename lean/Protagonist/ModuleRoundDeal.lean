import Protagonist.ModuleRoundWalk
import Protagonist.ModuleDisclosureBatch

namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
  {b c : Bool} {zones : V}


def dealingLib := after program.library "G6.发牌消息"
def giftLib := after dealingLib "G6.授予"

theorem links :
    Linked program.library "G6.发牌消息" "_单位" dealingMessages ∧
    Linked dealingLib "G6.授予" "_单位" grantConditions :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem boolean {us : List E} {y}
    (run : eval lib snap env (someOf us) = .ok y) : ∃ b, y = .b b := by
  induction us with
  | nil =>
    change eval _ _ _ (E.b false) = _ at run
    rw [E.b,eval.eq_1] at run;cases run;exact ⟨_,rfl⟩
  | cons u us ih =>
    change eval _ _ _ (either u (someOf us)) = _ at run
    rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
    · rw [E.b,eval.eq_1] at yes;cases yes;exact ⟨_,rfl⟩
    exact ih no

def sentTo (a : String) := if a == "J" then "绝望+1" else "希望+1"
def earned (a : String) (b c : Bool) := if a == "J" then c else b
def gift (a : String) : Message := ⟨who,"授予",[a,sentTo a,"1"]⟩
def mail (b c : Bool) (a : String) :=
  if earned a b c then [gift a] else []
def newMails (b c : Bool) :=
  mail b c "J" ++ mail b c "2" ++ mail b c "1" ++ mail b c "0"

def owner : E := v "持有人"
def enqueue :=
  let msg' := msg Deal.seats "授予" (fields [Deal.text owner,Deal.text (ownKind owner),txt "1"])
  E.cond (getsCard owner (v "授牌条件")) ((E.one .seq msg').cat (v "已通知")) (v "已通知")
def personal :=
  let a := v "亮给本人"
  msg (.one .seq owner) "手牌"
    (flat "亮给本人" (hand owner (v "新去向")) Casting.textT (fields [Deal.text a.second.first,Deal.text a.second.second]))
def dealing (zones : V) (b c : Bool) : Row :=
  [("授牌条件",.pair (.b b) (.b c)),("新去向",zones),("_单位",.b true)]
def notices (zones : V) (b c : Bool) (prev : V) (a : String) :=
  ("持有人",V.key "席" a) :: ("已通知",prev) :: dealing zones b c

theorem enqueue_read (lib snap zones b c a t vs) (mem : a ∈ ["0","1","2","J"]) :
    eval lib snap (notices zones b c (.many .seq t vs) a) enqueue =
      .ok (.many .seq t ((mail b c a).map Disclosure.pack ++ vs)) ∨
    eval lib snap (notices zones b c (.many .seq t vs) a) enqueue =
      .ok (.many .seq Deal.msgT ((mail b c a).map Disclosure.pack ++ vs)) := by
  have test : eval lib snap (notices zones b c (.many .seq t vs) a)
      (getsCard owner (v "授牌条件")) = .ok (.b (earned a b c)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;>
      simp +decide only [getsCard,owner,v,isJ,seat,E.eq,E.key,E.second,E.first,eval.eq_6,eval.eq_5,
        eval.eq_4,eval.eq_2,eval.eq_1,notices,dealing,List.lookup_cons,beq_self_eq_true,need,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,
        show ("授牌条件" == "持有人") = false by decide, show ("授牌条件" == "已通知") = false by decide,
        show ("已通知" == "持有人") = false by decide, beq_iff_eq,V.key.injEq,true_and] <;> rfl
  rw [enqueue,Death.eval_cond test]
  by_cases yes : earned a b c = true
  · right
    rw [if_pos yes,mail,if_pos yes]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;>
      simp +decide only [E.cat,E.one,msg,Deal.seats,E.pair,fields,List.foldr_cons,List.foldr_nil,
        Deal.text,ownKind,isJ,action,seat,txt,E.key,E.eq,E.empty,owner,v,eval.eq_1,eval.eq_2,
        eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,beq_self_eq_true,need,notices,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,
        show ("授牌条件" == "持有人") = false by decide, show ("授牌条件" == "已通知") = false by decide,
        show ("已通知" == "持有人") = false by decide, beq_iff_eq,V.key.injEq,true_and] <;> rfl
  left
  rw [if_neg yes,mail,if_neg yes,v,eval.eq_2];rfl

end Joint.ModuleSupport.Delta.StartRound
