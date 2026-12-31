import Protagonist.ModuleEventDetect

/-! 强制成立的四个并列来源。绝望与监视者同盘且本人也可作监视者。
    监视者、侦探等仅提供强制通过，仍须检查生死和禁止。 -/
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


def watching (r : Seed) (g : Input) (d : Digits) (p : Panel) (x : String) :=
  0 < p.count x "绝" && (p.atZone (p.zone x)).any (fun y => nowRole r g d p y == "监视者")

def forced (r : Seed) (g : Input) (d : Digits) (p : Panel) (item : Item) (x area : String) :=
  nowRole r g d p x == "强迫症" || item.key == "AHR.E6" ||
    detects r g d p x area || watching r g d p x

theorem Announcement.forced (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (view : TrialView r g d e.start.prior (Source.view (snapshot s)) item)
    (member : x ∈ item.names) (area : String) :
    eval eligibleLib (Source.view (snapshot s)) (trial x (.key "区域" area))
      (Rule.Event.forced contender facing) =
        .ok (.b (forced r g d e.start.prior item x area)) := by
  have b := h.at_board dec init
  have mem := view.actor _ member
  let ctx := trial x (.key "区域" area)
  let snap := Source.view (snapshot s)
  have arg : eval eligibleLib snap ctx contender = .ok (.key "卡" x) := candidate_key
  have need : eval eligibleLib snap ctx (lt (.n 0) (Stock.count contender "绝")) =
      .ok (.b (0 < e.start.prior.count x "绝")) :=
    Death.eval_at_bin .lt (nat_eval 0) (b.counter (view.valid _ mem) (by decide) arg "绝")
  obtain ⟨_,read,perm⟩ := view.same_zone x (.key "区域" area)
  have seen := view.some_role "监视者" (name:="监视卡") (by decide) read perm
    (fun _ mem => (List.mem_filter.mp mem).1)
  have act : eval eligibleLib snap ctx (event "AHR.E6") = .ok (.key "事件" "AHR.E6") := by
    rw [event,E.key,eval.eq_1];rfl
  have stop : eval eligibleLib snap ctx (.b false) = .ok (.b false) := by rw [E.b,eval.eq_1];rfl
  have run := or_eval (view.role_is mem arg "强迫症")
    (or_eval (cmp (view.actual.actual _ _) act)
      (or_eval (h.detect dec init loaded view x area) (or_eval (and_eval need seen) stop)))
  simp only [Bool.or_false,← Bool.or_assoc] at run
  exact run

end Joint.ModuleSupport.Origin
