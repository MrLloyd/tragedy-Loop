import Protagonist.ModuleEventFailureHero
import Protagonist.ModuleEventHero

/-! 实际新增死者必导致本席完整盘上的一条差分。将此人、该盘和
    角色轴上的同一个槽联系起来，不以耗护或别人的死亡充当见证。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace EventFailure
open Prior Origin.Incident
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {note key actor : String} {middle late : List Read}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def keyDeath (p : Scope) (x y : Panel) :=
  ∃ k ∈ y.dead, k ∉ x.dead ∧ (p.atRole x k (deathKey p x)).holds "0" = true

def killed (p : Scope) (xs : List Read) := ∃ b ∈ xs, keyDeath p b.prior b.post

theorem selected {p : Scope} :
    Selected (deaths p e) ↔ killed p e.body := by
  simp only [Selected,deaths,List.mem_flatMap,List.mem_filter,List.mem_map,
    Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨b,⟨inBody,_⟩,k,⟨m,fresh⟩,rfl⟩,yes⟩
    exact ⟨b,inBody,k,m,fun h => fresh (List.contains_iff_mem.mpr h),yes⟩
  · rintro ⟨b,inBody,k,mem,absent,hit⟩
    have test : b.prior.dead.contains k ≠ true := fun h => absent (List.contains_iff_mem.mp h)
    have death : b.hasDeath = true := List.any_eq_true.mpr
      ⟨k,mem,by simp [absent]⟩
    exact ⟨_,⟨b,⟨inBody,by simp [death]⟩,k,⟨mem,test⟩,rfl⟩,hit⟩

theorem same_if_quiet {p p' : Panel} (chain : Contiguous p xs p')
    (fixed : ∀ b ∈ xs, b.post = b.prior) : p = p' := by
  induction chain with
  | nil => rfl
  | cons _ ih =>
    exact (fixed _ List.mem_cons_self).symm.trans
      (ih (fun _ m => fixed _ (List.mem_cons_of_mem _ m)))

theorem panel_required (hop : Hop a s t xs) (diff : Received s a ≠ Received t a) :
    ∃ b ∈ xs, b.kind = "盘面" := by
  by_cases yes : ∃ b ∈ xs, b.kind = "盘面"
  · exact yes
  apply False.elim
  apply diff
  apply same_if_quiet hop.chain
  intro b mem
  have no : b.msg.1 ≠ "盘面" := fun eq => yes ⟨b,mem,eq⟩
  rw [hop.read mem,Panel.step,if_neg (by simpa using no)]

theorem death_iff {p : Scope} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : Intact root) (reach : Reach Round.program root s) (hop : Hop a s t xs) :
    killed p xs ↔ keyDeath p (Received s a) (Received t a) := by
  constructor
  · rintro ⟨b,mem,hit⟩
    have panel : b.kind = "盘面" := by
      by_cases tag : b.kind = "盘面"
      · exact tag
      have no : b.msg.1 ≠ "盘面" := tag
      obtain ⟨k,m,absent,_⟩ := hit
      rw [hop.read mem,Panel.step,if_neg (by simpa using no)] at m
      contradiction
    have seen := (hop.panel init reach safe mem panel).2
    rw [seen.before,seen.after] at hit
    exact hit
  · intro hit
    have diff : Received s a ≠ Received t a := by
      obtain ⟨_,m,absent,_⟩ := hit
      intro eq
      rw [eq] at absent
      contradiction
    obtain ⟨b,mem,panel⟩ := panel_required hop diff
    have seen := (hop.panel init reach safe mem panel).2
    exact ⟨b,mem,by rw [seen.before,seen.after]; exact hit⟩

theorem killed_311 (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root s) (seat : a ∈ who) (act : ActualStep s t n l ms)
    (pt : n.node.point = 311) (frame : Frame d root a e s n)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    killed (exactScope r g d) (slice s a ms) ↔ fatal t := by
  have hop : Hop a s t (slice s a ms) := ⟨_,_,_,act.norm,act.lab,act.ran,act.sent,rfl⟩
  rw [death_iff init.1 (intact_origin dec init) reach hop]
  change _ ↔ Track.Fatal t
  rw [Track.failure_origins dec init reach seat act pt frame line]
  have next := Reach.extend reach act.edge
  have known := (Sites.reachable init.1 next seat (intact_origin dec init)).listed dec init next
  refine exists_congr fun k => and_congr_right fun m => and_congr_right fun _ => ?_
  dsimp only [Scope.atRole,Scope.slot]
  rw [(cast dec init).read (known.2 _ m)]
  rfl

end EventFailure

end Joint.ModuleSupport.Delta
