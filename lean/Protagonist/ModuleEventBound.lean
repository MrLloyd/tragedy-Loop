import Protagonist.ModuleEventCriteria

/-! 单人事件在同一份完整分配上的传播表达。仅剩三个非单值量，
    分别是手下当天禁用、侦探原点以及未查到的限度。 -/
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


def sweep (p : Panel) (x : String) (lo : Bool) (y : String) :=
  if y == "大人物" then
    if lo then p.zone y == p.zone x && p.territory == some (p.zone x)
    else p.zone y == p.zone x || p.territory.isNone || p.territory == some (p.zone x)
  else p.zone y == p.zone x

def broad (r : Seed) (g : Input) (d : Digits) (p : Panel) (x : String) (lo : Bool) :=
  r.m == "MC" && p.meter == 0 &&
    p.living.any (fun y => nowRole r g d p y == "侦探" && sweep p x lo y)

def certainForce (r : Seed) (g : Input) (d : Digits) (p : Panel) (item : Item) (x : String) (lo : Bool) :=
  nowRole r g d p x == "强迫症" || item.key == "AHR.E6" ||
    broad r g d p x lo || watching r g d p x

def thresholdBound (r : Seed) (g : Input) (d : Digits) (p : Panel) (item : Item) (x : String) (lo : Bool) :=
  match listedLimit (exactScope r g d) x with
  | some n => reached r g d p x item n
  | none => !lo

def checkFace (scope : Scope) (b : Panel) (lo : Bool) (a name : String) :=
  if lo then scope.certain b a name else scope.possible b a name

theorem scan_eq {xs : List String} {f g : String → Bool} (eq : ∀ x ∈ xs, f x = g x) :
    xs.any f = xs.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact exists_congr fun x => and_congr_right fun m => by rw [eq _ m]

theorem check_face (h : Cast r g d) (active : ListedPanel g p) (lo : Bool) (name : String)
    (y : String) (m : y ∈ p.living) :
    checkFace (exactScope r g d) p lo y name = (nowRole r g d p y == name) := by
  cases lo <;> simp [checkFace,Scope.certain,Scope.possible,Origins.slot_one h (active.active m),nowRole]

theorem normalized (h : Cast r g d) (active : ListedPanel g p) (lo : Bool) (x : String) (item : Item) :
    (exactScope r g d).pass p item x (nowRole r g d p x) lo = true ↔
      p.live x = true ∧ (lo = true → x ≠ "手下") ∧ blocked r g d p x = false ∧
      (certainForce r g d p item x lo = true ∨ thresholdBound r g d p item x lo = true) := by
  let sc := exactScope r g d
  let role := nowRole r g d p x
  let zone := p.atZone (p.zone x)
  let seen := checkFace sc p lo
  let banned := fun y => if lo then sc.possible p y "预言家" else sc.certain p y "预言家"
  have block : zone.any (fun y => y != x && banned y) = blocked r g d p x := by
    rw [blocked,nearby,List.any_filter]
    refine scan_eq ?_
    intro y m
    have eq := check_face h active (!lo) "预言家" y (List.mem_filter.mp m).1
    cases lo <;> rw [←eq] <;> rfl
  have detect : p.living.any (fun y => seen y "侦探" && sweep p x lo y) =
      p.living.any (fun y => nowRole r g d p y == "侦探" && sweep p x lo y) := by
    refine scan_eq ?_
    intro y m
    exact congrArg (· && sweep p x lo y) (check_face h active lo "侦探" y m)
  have watch : zone.any (seen · "监视者") = zone.any (fun y => nowRole r g d p y == "监视者") :=
    scan_eq (fun y m => check_face h active lo "监视者" y (List.mem_filter.mp m).1)
  have hint : p.living.any (seen · "预言家") = p.living.any (fun y => nowRole r g d p y == "预言家") :=
    scan_eq (check_face h active lo "预言家")
  let scale := if x == "教主" then 2 else 1
  let easier := if ["前兆","送葬","冲动杀人"].contains item.actual then scale else 0
  let hard := if item.actual == "猎奇杀人" then scale else 0
  let bonus := g.p.x.contains "MZ.R9" && role == "平民" && p.living.any (seen · "预言家")
  let test := r.m == "MC" && p.meter == 0 && p.living.any (fun y => seen y "侦探" && sweep p x lo y)
  let force := role == "强迫症" || item.key == "AHR.E6" || test ||
    (0 < p.count x "绝" && zone.any (seen · "监视者"))
  let amount := match listedLimit sc x with
    | none => !lo
    | some n => decide (n + hard ≤ sc.score p x item.actual role + easier + (if bonus then 1 else 0))
  have count : amount = thresholdBound r g d p item x lo := by
    unfold amount bonus
    rw [hint]
    unfold thresholdBound
    change _ = match listedLimit sc x with
      | some n => reached r g d p x item n
      | none => !lo
    cases listedLimit sc x
    · rfl
    · unfold reached
      simp only [Nat.add_assoc]
      rfl
  have auto : force = certainForce r g d p item x lo := by
    unfold force test
    rw [detect,watch]
    rfl
  change (if !p.live x then false else if (lo && x == "手下") || zone.any (fun y => y != x && banned y)
    then false else if force then true else amount) = true ↔ _
  rw [block,auto,count]
  cases lo <;> simp [Bool.or_eq_true,and_assoc]

end Joint.ModuleSupport.Origin
