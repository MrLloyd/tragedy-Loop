import Protagonist.ModuleEventTrial

/-! 角色事件的正式计分：标题优先级、生效面、AI 全部实物、
    祭品与 MC.R3 的附加项全部用 301 之前的同一快照。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {p : Panel} {w : Row} {x : String} {z : V} {item : Item}

def realTitle := Rule.Event.findTitle Rule.Event.actual

theorem TrialView.score (h : TrialView r g d p snap item)
    (member : x ∈ item.names) (z : V) :
    eval eligibleLib snap (trial x z) (Rule.Event.score contender realTitle) =
      .ok (.n ((exactScope r g d).score p x item.actual (nowRole r g d p x))) := by
  obtain ⟨_,b⟩ := h.board
  have present := h.actor x member
  have valid := h.valid _ present
  have key := candidate_key (lib:=eligibleLib) (snap:=snap) (x:=x) (z:=z)
  have title := h.title (trial x z)
  have mode : eval eligibleLib snap (trial x z) (moduleIs "AHR") = .ok (.b (r.m == "AHR")) :=
    cmp (field_now h.mode) (by rw [E.key,eval.eq_1];rfl)
  have light : eval eligibleLib snap (trial x z) (txt "希望之光") = .ok (.key "文本" "希望之光") := by
    rw [txt,E.key,eval.eq_1];rfl
  have mc : eval eligibleLib snap (trial x z) ((f "y").eq (rule "MC.R3")) =
      .ok (.b (g.p.y == "MC.R3")) :=
    cmp (field_now b.main) (by rw [rule,E.key,eval.eq_1];rfl)
  have plot := in_list title ["阴谋活动","廷达罗斯之嗅","空想事件"]
  have friendly := or_eval (cmp title light) (and_eval mode (gauge_read b.full b.meter b.sync))
  have add := or_eval (h.role_is present key "祭品")
    (and_eval mc (in_list title ["连续杀人","自杀"]))
  have subtracted : eval eligibleLib snap (trial x z)
      (sub (Stock.count contender "密") (Stock.count contender "希")) =
      .ok (.n (p.count x "密" - p.count x "希")) :=
    Death.eval_at_bin .sub (b.counter valid (by decide) key "密") (b.counter valid (by decide) key "希")
  have extra := trial_have (encode:=V.n) add subtracted (Delta.nat_eval 0)
  have total : eval eligibleLib snap (trial x z) (Rule.Event.plus (Stock.uneasy contender)
      (.cond (either (Rule.Event.roleIs contender "祭品") (both ((f "y").eq (rule "MC.R3"))
        ((klist "文本" ["连续杀人","自杀"]).has realTitle)))
        (sub (Stock.count contender "密") (Stock.count contender "希")) (.n 0))) =
      .ok (.n (p.uneasy x + if nowRole r g d p x == "祭品" ||
        (g.p.y == "MC.R3" && ["连续杀人","自杀"].contains item.actual)
          then p.count x "密" - p.count x "希" else 0)) :=
    Death.eval_at_bin .add (b.uneasy valid (by decide) key) extra
  exact trial_have (encode:=V.n) plot (b.local_plot valid (by decide) key)
    (trial_have (encode:=V.n) friendly (b.friendly valid (by decide) key)
      (trial_have (encode:=V.n) (trial_eq _ _ _ _ "AI") (physical b valid) total))

end Joint.ModuleSupport.Origin
