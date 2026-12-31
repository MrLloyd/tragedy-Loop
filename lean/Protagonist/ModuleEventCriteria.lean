import Protagonist.ModuleEventBan

/-! G8 逐项还原通过条件。无论限度能否由公开盘确定，都保留正式
    求值的成功判定，不把求值失败当作未发生。 -/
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


def blocked (r : Seed) (g : Input) (d : Digits) (p : Panel) (x : String) :=
  (nearby p x).any fun y => nowRole r g d p y == "预言家"

theorem Announcement.allowed (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (view : TrialView r g d e.start.prior (Source.view (snapshot s)) item) (x : String) (z : V) :
    ∃ ban : Bool, (ban = true → x = "手下") ∧
    eval eligibleLib (Source.view (snapshot s)) (trial x z) (no (Rule.Event.forbidden contender)) =
      .ok (.b (!(ban || blocked r g d e.start.prior x))) := by
  have b := h.at_board dec init
  obtain ⟨_,read,typed⟩ := b.full "eventBan" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  obtain ⟨_,got,good⟩ := Ban.on_path init.1 h.pre
  rw [read] at got;cases got
  refine ⟨xs.contains (.key "卡" x),fun m => (V.key.inj (good _ (has_many.mpr (List.contains_iff_mem.mp m)))).2,?_⟩
  obtain ⟨_,here,perm⟩ := view.other x z
  have near := view.some_role "预言家" (name:="邻座") (by decide) here perm
    (fun _ m => (List.mem_filter.mp (List.mem_filter.mp m).1).1)
  have actual := (visible_lookup (show grant Round.program.schema 310 .now "eventBan" = some (seqT cardT)
      from rfl) (snapshot s).now).trans read
  have test : eval eligibleLib (Source.view (snapshot s)) (trial x z) ((f "eventBan").has contender) =
      .ok (.b (xs.contains (.key "卡" x))) :=
    by rw [E.has,Death.eval_at_bin _ (field_now actual) candidate_key]; rfl
  exact Death.eval_at_un .not (or_eval test near)

theorem both_yes {lib a b} :
    eval lib snap env (both a b) = .ok (.b true) ↔
      eval lib snap env a = .ok (.b true) ∧ eval lib snap env b = .ok (.b true) :=
  ⟨Progress.checked_both,fun h => and_eval h.1 h.2⟩

theorem either_yes {lib a b bit} (check : eval lib snap env a = .ok (.b bit)) :
    eval lib snap env (either a b) = .ok (.b true) ↔ bit = true ∨ eval lib snap env b = .ok (.b true) := by
  rw [either,Death.eval_cond check]
  cases bit <;> simp [true_eval]

def earns (snap : Snapshot) (x zone : String) :=
  eval eligibleLib snap (trial x (.key "区域" zone)) (Rule.Event.reaches contender realTitle) =
    .ok (.b true)

theorem Announcement.criteria (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (view : TrialView r g d e.start.prior (Source.view (snapshot s)) item)
    (member : x ∈ item.names) (area : String) :
    ∃ ban : Bool, (ban = true → x = "手下") ∧
      (eligible (Source.view (snapshot s)) x (.key "区域" area) ↔
        e.start.prior.live x = true ∧ ban = false ∧ blocked r g d e.start.prior x = false ∧
        (Origin.forced r g d e.start.prior item x area = true ∨ earns (Source.view (snapshot s)) x area)) := by
  obtain ⟨ban,bound,known⟩ := h.allowed dec init view x (.key "区域" area)
  refine ⟨_,bound,?_⟩
  change eval eligibleLib _ (trial x (.key "区域" area))
    (both (live.has contender) (both (no (Rule.Event.forbidden contender))
      (both (either (Rule.Event.forced contender facing) (Rule.Event.reaches contender realTitle))
        (.b true)))) = .ok (.b true) ↔ _
  rw [both_yes,both_yes,both_yes,either_yes (h.forced dec init loaded view member area),known,
    view.alive,true_eval]
  simp [earns,and_assoc]

end Joint.ModuleSupport.Origin
