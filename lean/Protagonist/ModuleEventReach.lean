import Protagonist.ModuleEventNear

/-! 限度已知时的正式判定。教主调整两个单位。预言家对平民的放宽
    与同区预言家的禁止独立读取，禁止在外层先决。 -/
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

def omen (r : Seed) (g : Input) (d : Digits) (p : Panel) (x : String) :=
  g.p.x.contains "MZ.R9" && nowRole r g d p x == "平民" &&
    p.living.any (fun y => nowRole r g d p y == "预言家")

def reached (r : Seed) (g : Input) (d : Digits) (p : Panel) (x : String) (item : Item) (n : Nat) :=
  let scale := if x == "教主" then 2 else 1
  let easier := if ["前兆","送葬","冲动杀人"].contains item.actual then scale else 0
  let hard := if item.actual == "猎奇杀人" then scale else 0
  decide (n + hard ≤ (exactScope r g d).score p x item.actual (nowRole r g d p x) +
    (easier + (if omen r g d p x then 1 else 0)))

theorem TrialView.reaches (h : TrialView r g d p snap item) (member : x ∈ item.names)
    (z : V) {n : Nat} (limit : listedLimit (exactScope r g d) x = some n) :
    eval eligibleLib snap (trial x z) (Rule.Event.reaches contender realTitle) =
      .ok (.b (reached r g d p x item n)) := by
  obtain ⟨_,b⟩ := h.board
  have key := candidate_key (lib:=eligibleLib) (snap:=snap) (x:=x) (z:=z)
  have title := h.title (trial x z)
  have step := trial_have (encode:=V.n) (trial_eq eligibleLib snap x z "教主") (nat_eval 2) (nat_eval 1)
  have atTitle : eval eligibleLib snap (trial x z) (txt "猎奇杀人") =
      .ok (.key "文本" "猎奇杀人") := by rw [txt,E.key,eval.eq_1];rfl
  have more := trial_have (encode:=V.n) (cmp title atTitle) step (nat_eval 0)
  have less := trial_have (encode:=V.n) (in_list title ["前兆","送葬","冲动杀人"]) step (nat_eval 0)
  obtain ⟨_,read,perm⟩ := h.living (trial x z)
  have seen := h.some_role "预言家" (name:="预言家") (by decide) read perm (List.Subset.refl _)
  have trigger := and_eval (b.owns "MZ.R9")
    (and_eval (h.role_is (h.actor _ member) key "平民") (and_eval seen true_eval))
  simp only [Bool.and_true,← Bool.and_assoc] at trigger
  have bonus := trial_have (encode:=V.n) trigger (nat_eval 1) (nat_eval 0)
  have score := h.score member z
  have threshold := trial_limit h.limit limit eligibleLib z
  exact Death.eval_at_bin .le (Death.eval_at_bin .add threshold more)
    (Death.eval_at_bin .add score (Death.eval_at_bin .add less bonus))

end Joint.ModuleSupport.Origin
