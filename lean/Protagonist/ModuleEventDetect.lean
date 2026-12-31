import Protagonist.ModuleEventGauge
import Protagonist.ModulePlacedKeyFace

/-! 侦探的角色来源和选区。非 MC 由同一张 F1 身份表排除前后两面，
    MC 的零槽由实际轨迹保证，读大人物的区域时使用本次选区。 -/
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


theorem detective_module {m} (mem : "侦探" ∈ nativeRoles m) : m = "MC" := by
  have actual : "侦探" ∈ Make.identities m := by simpa [nativeRoles] using mem
  have table : (Make.table Constants.identities).all fun
      | .pair (.key _ k) (.pair _ (.pair (.key _ y) _)) => y != "侦探" || k == "MC"
      | _ => true := by decide +kernel
  obtain ⟨row,seen,hit⟩ := List.mem_filterMap.mp actual
  have entry := List.all_eq_true.mp table _ seen
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  rename_i eq
  rw [← beq_iff_eq.mp eq];simpa using entry

theorem detective_only (cast : Cast r g d) (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (eq : nowRole r g d p x = "侦探") : r.m = "MC" := by
  let scope := exactScope r g d
  let base := slot g d x
  have ok : Native r.m (scope.face x base) := by
    rw [Scope.face]
    split
    · exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩
    · exact initial_native scope (cast.native loaded x) x
  have bad : (scope.face x base).front = "侦探" → r.m = "MC" :=
    fun e => detective_module (e ▸ ok.1)
  change scope.current p x base = _ at eq
  rw [Scope.current] at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rw [Scope.dealt] at eq
  split at eq <;> try contradiction
  split at eq
  · cases e : (scope.face x base).back with
    | none => rw [e] at eq;exact bad eq
    | some y =>
      rw [e] at eq
      change y = "侦探" at eq
      subst y
      exact detective_module (ok.2 _ e).1
  · exact bad eq

def surveillance (r : Seed) (g : Input) (d : Digits) (p : Panel) (x area : String) :=
  p.living.any fun y => nowRole r g d p y == "侦探" &&
    (if y == "大人物" then area else p.zone y) == p.zone x

def detection :=
  let b := v "侦探候选"
  let zone := E.cond (b.eq (Casting.card "大人物")) facing (atArea b)
  anyOf "侦探候选" live (both (Rule.Event.roleIs b "侦探") (zone.eq (atArea contender)))

theorem TrialView.scan (h : TrialView r g d p snap item) (x area : String) :
    eval eligibleLib snap (trial x (.key "区域" area)) detection =
      .ok (.b (surveillance r g d p x area)) := by
  obtain ⟨_,b⟩ := h.board
  obtain ⟨xs,read,perm⟩ := h.living (trial x (.key "区域" area))
  rw [surveillance,← perm_any perm]
  refine role_any (by decide) read _ ?_
  intro y m
  let ctx := ("侦探候选",V.key "卡" y)::("累计.侦探候选",V.b false)::trial x (.key "区域" area)
  have arg : eval eligibleLib snap ctx (v "侦探候选") = .ok (.key "卡" y) := by rw [v,eval.eq_2];rfl
  have chief : eval eligibleLib snap ctx (Casting.card "大人物") = .ok (.key "卡" "大人物") := by
    rw [Casting.card,E.key,eval.eq_1];rfl
  have entry : eval eligibleLib snap ctx contender = .ok (.key "卡" x) := by
    rw [contender,E.first,v,eval.eq_4,eval.eq_2];rfl
  have region : eval eligibleLib snap ctx facing = .ok (.key "区域" area) := by
    rw [facing,E.second,v,eval.eq_4,eval.eq_2];rfl
  have whereAt := trial_have (encode:=V.key "区域") (cmp arg chief) region
    (b.region (k:="实区") (by decide) (by decide) arg)
  exact and_eval (h.role_is (h.names.active (perm.subset m)) arg "侦探")
    (cmp whereAt (b.region (k:="实区") (by decide) (by decide) entry))

def detects (r : Seed) (g : Input) (d : Digits) (p : Panel) (x area : String) :=
  r.m == "MC" && p.meter == 0 && surveillance r g d p x area

theorem Announcement.detect (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (view : TrialView r g d e.start.prior (Source.view (snapshot s)) item) (x area : String) :
    eval eligibleLib (Source.view (snapshot s)) (trial x (.key "区域" area))
      (both ((f "meter").eq (.un .just (.n 0))) detection) =
        .ok (.b (detects r g d e.start.prior x area)) := by
  have b := h.at_board dec init
  have mode : s.now.lookup "m" = some (.key "模组" r.m) :=
    configured dec init h.pre (k:="m") (by decide)
  have scan := view.scan x area
  by_cases mc : r.m = "MC"
  · rw [detects,show (r.m == "MC") = true by simp [mc],Bool.true_and]
    exact and_eval (Gauge.detected b init.1 h.pre mode mc) scan
  · have none : surveillance r g d e.start.prior x area = false := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨y,_,ok⟩ := List.any_eq_true.mp (show surveillance r g d e.start.prior x area = true by simpa using bad)
      exact mc (detective_only (cast dec init) loaded (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1))
    obtain ⟨value,got,_⟩ := b.full "meter" _ rfl
    have check : eval eligibleLib (Source.view (snapshot s)) (trial x (.key "区域" area))
        ((f "meter").eq (.un .just (.n 0))) = .ok (.b (value == .just (.n 0))) := by
      rw [E.eq,eval.eq_5,field_now (b.meter.trans got),eval.eq_4,E.n,eval.eq_1];rfl
    rw [and_eval check scan,detects,none,Bool.and_false,Bool.and_false]

end Joint.ModuleSupport.Origin
