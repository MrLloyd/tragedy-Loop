import Protagonist.ModuleRoundHistory
import Protagonist.ModuleRoundGrant

/-! G6 正式发牌条件的两位求值，与本轮读点的授予实物完全一致。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Rule.Death Real
variable {b : Panel} {w : Row}

variable {due : Bool}
def extraCard (g : Input) :=
  g.p.x.any (["BTX+.R13","AHR.R11","LL.R12"].contains ·)
def hopeBase (z : Seed) (g : Input) (e : Section) :=
  e.start.post.cycle == z.loops && extraCard g
def despairBase (z : Seed) (g : Input) (e : Section) :=
  (z.m == "AHR" && e.start.post.cycle == 1) ||
  (extraCard g && e.start.post.cycle % 2 == 0)

theorem lookBeyond (b : Board z g d w b snap) :
    eval lib snap env Deal.beyond = .ok (.b (extraCard g)) := by
  have no : eval lib snap env (.b false) = .ok (.b false) := by rw [E.b,eval.eq_1];rfl
  have res := or_eval (b.owns "BTX+.R13") (or_eval (b.owns "AHR.R11") (or_eval (b.owns "LL.R12") no))
  have eq : extraCard g = (g.p.x.contains "BTX+.R13" || g.p.x.contains "AHR.R11" ||
      g.p.x.contains "LL.R12") := by
    apply Bool.eq_iff_iff.mpr
    simp only [extraCard,List.any_eq_true,List.contains_iff_mem,Bool.or_eq_true,
      List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨a,m,rfl|rfl|rfl⟩ <;> simp [m]
    · rintro ((m|m)|m)
      · exact ⟨_,m,Or.inl rfl⟩
      · exact ⟨_,m,Or.inr (Or.inl rfl)⟩
      · exact ⟨_,m,Or.inr (Or.inr rfl)⟩
  rw [eq]
  simpa only [Deal.beyond,someOf,List.foldr_cons,List.foldr_nil,Bool.or_false,Bool.or_assoc] using res

theorem count_equal {x y : E} {i j : Nat}
    (left : eval lib snap env x = .ok (.n i)) (right : eval lib snap env y = .ok (.n j)) :
    eval lib snap env (x.eq y) = .ok (.b (i == j)) := by
  rw [E.eq,eval_at_bin _ left right]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem even_cycle {k : Nat} (read : snap.now.lookup "loop" = some (.n k)) :
    eval lib snap env ((E.bin .mod (f "loop") (.n 2)).eq (.un .just (.n 0))) =
    .ok (.b (k % 2 == 0)) := by
  simp only [E.eq,E.n,f,eval.eq_5,eval.eq_4,eval.eq_3,eval.eq_1,readAt,read,need,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  apply congrArg Except.ok
  apply congrArg V.b
  apply Bool.eq_iff_iff.mpr
  simp

theorem GrantView.conditions (h : GrantView z g d e snap due) (link : Ledger.LiveLink lib) :
    eval lib snap env grantConditions =
      .ok (.pair (.b (due || hopeBase z g e || selectedHope z g d e))
        (.b (despairBase z g e || selectedLoss z g d e))) := by
  obtain ⟨_,board⟩ := h.current
  have no : eval lib snap env (.b false) = .ok (.b false) := by rw [E.b,eval.eq_1];rfl
  have loop : eval lib snap env (f "loop") = .ok (.n e.start.post.cycle) := field_now h.round
  have same := count_equal loop (field_now h.total)
  have one := count_equal loop (x := f "loop") (y := .n 1) (j := 1) (by rw [E.n,eval.eq_1];rfl)
  have mode : eval lib snap env (moduleIs "AHR") = .ok (.b (z.m == "AHR")) := by
    have key : eval lib snap env (.key "模组" "AHR") = .ok (.key "模组" "AHR") := by rw [E.key,eval.eq_1];rfl
    rw [moduleIs,E.eq,eval_at_bin _ (field_now h.mode) key]
    simp only [Binary.apply,key_test]
  have yes := or_eval (field_now h.pending) (or_eval (and_eval (lookBeyond board) same)
    (or_eval (h.positive link) no))
  have neg := or_eval (and_eval mode one) (or_eval (and_eval (lookBeyond board) (even_cycle h.round))
    (or_eval (h.negative link) no))
  have pair := eval_at_bin .pair yes neg
  rw [show (extraCard g && e.start.post.cycle == z.loops) = hopeBase z g e from Bool.and_comm _ _] at pair
  simpa only [grantConditions,someOf,List.foldr_cons,List.foldr_nil,Bool.or_false,Bool.or_assoc,
    priorMatch,positiveOld,negativeOld,fragment,person,despairBase,Binary.apply] using pair


def expectedDue (c : Context) (z : Seed) (e : Section) :=
  (z.m == "AHR" || z.m == "LL") && c.happened (e.start.post.cycle - 1) ["遗言"]
def callSeen (c : Context) (e : Section) := c.notifications.any fun r =>
  r.prior.cycle + 1 == e.start.post.cycle && r.kind == "友好声明" && r.msg.2.head? == some "AI"
def storySeen (c : Context) (z : Seed) (g : Input) (d : Digits) (e : Section) :=
  c.events.any fun b => b.start.prior.cycle + 1 == e.start.post.cycle && b.code == "遗言" &&
    b.announced && !(exactScope z g d).names.contains "黑猫"

structure Due (c : Context) (z : Seed) (g : Input) (d : Digits) (e : Section) (flag : Bool) : Prop where
  reason : flag = true → expectedDue c z e = true ∨ callSeen c e = true
  effect : expectedDue c z e = true → storySeen c z g d e = true → flag = true

theorem grant_of_due (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (data : PhaseSection root t v.seat e s u x pre tail middle late)
    (ok : test e.start = true) (count : z.loops = q.header.loops)
    (flags : ∀ b, s.now.lookup "dueGrant" = some (.b b) → Due (observed t q v) z g d e b) :
    Origins.GrantOK (observed t q v) (exactScope z g d) e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pos,neg,act,key,step,actual,hope,loss⟩ :=
    grant_step init.1 (intact_origin dec init) data ok
  obtain ⟨due,read,h⟩ := gift_view dec init data ok act key step
  specialize flags due read
  have link : Ledger.LiveLink giftLib := ⟨_,_,rfl,rfl,rfl⟩
  rw [h.conditions link] at actual
  cases actual
  let c := observed t q v
  let yes := due || hopeBase z g e || selectedHope z g d e
  let no := despairBase z g e || selectedLoss z g d e
  let full := e.exit.isSome || e.body.any (·.kind == "盘面")
  unfold Origins.GrantOK
  simp only [hope,loss,h.hope,h.despair]
  change (if yes && expectedDue c z e then True else
    if !full && !yes || yes && callSeen c e then True else
      yes = true ↔ ((e.start.post.cycle == q.header.loops && extraCard g) ||
        expectedDue c z e && storySeen c z g d e) = true ∨ selectedHope z g d e = true) ∧
    (if !full && !no then True else no = true ↔
      despairBase z g e = true ∨ selectedLoss z g d e = true)
  rw [←count]
  constructor
  · split
    · trivial
    · split
      · trivial
      · rename_i notDue notCalled
        constructor
        · intro hit
          rcases Bool.or_eq_true_iff.mp hit with base|role
          · rcases Bool.or_eq_true_iff.mp base with pending|last
            · rcases flags.reason pending with announced | called
              · exact False.elim (notDue (Bool.and_eq_true_iff.mpr ⟨hit,announced⟩))
              · exact False.elim (notCalled (Bool.or_eq_true_iff.mpr
                  (.inr (Bool.and_eq_true_iff.mpr ⟨hit,called⟩))))
            · exact .inl (Bool.or_eq_true_iff.mpr (.inl last))
          · exact .inr role
        · rintro (done|role)
          · rcases Bool.or_eq_true_iff.mp done with last|will
            · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr last)))
            · obtain ⟨occur,story⟩ := Bool.and_eq_true_iff.mp will
              exact Bool.or_eq_true_iff.mpr (.inl
                (Bool.or_eq_true_iff.mpr (.inl (flags.effect occur story))))
          · exact Bool.or_eq_true_iff.mpr (.inr role)
  · split
    · trivial
    · exact Bool.or_eq_true_iff

end Joint.ModuleSupport.Delta.StartRound
