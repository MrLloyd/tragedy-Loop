import Protagonist.ModuleIncidentCalm
import Protagonist.ModuleEventAreaBatch

/-! 逐实际盘差读区域成本。主人公死亡按各条消息的同席前缀取批次证人，区分同批盘差和教主重复结算。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

theorem hero_true (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    heroSource (exactScope z g d) e ⟨key,actor⟩ = true := by
  unfold heroSource
  split
  · rfl
  rename_i h
  have m : (exactScope z g d).m = z.m := rfl
  simp only [m,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,not_or,Bool.not_eq_false] at h
  obtain ⟨active,plain,unbound⟩ := hero_kind dec init reach mem line h.1 h.2
  rw [if_neg (by simpa [active] using plain)]
  cases area : (Item.mk key actor).area? with
  | none => exact List.contains_iff_mem.mpr (unbound area)
  | some zone =>
    apply List.all_eq_true.mpr
    intro r inside
    apply Bool.or_eq_true_iff.mpr
    by_cases kind : r.kind = "主人公死亡"
    · right
      obtain ⟨_,_,_,_,_,_,_,before,f,hero,seat,row,hit,le,prior⟩ :=
        hero_at dec init reach mem inside kind h.2
      have paid := Track.area_hero dec init loaded seat before f line (by rw [area];rfl) hero
      rw [area] at paid
      apply List.any_eq_true.mpr
      exact ⟨row,hit,Bool.and_eq_true_iff.mpr ⟨decide_eq_true le,decide_eq_true (by rw [prior];exact paid)⟩⟩
    exact .inl (bne_iff_ne.mpr kind)

theorem area_true (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (area : (Item.mk key actor).area?.isSome = true) :
    (e.body.all fun row => !(row.spent || row.hasDeath) ||
      decide (1 ≤ row.prior.areaPlot (exactScope z g d).plan.y
        ((Item.mk key actor).area?.getD ""))) = true := by
  apply List.all_eq_true.mpr
  intro r inside
  cases h : (r.spent || r.hasDeath)
  · rfl
  rw [Bool.or_comm] at h
  exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true
    (Track.area_needed dec init loaded reach mem line area ⟨inside,h⟩)))

end Joint.ModuleSupport.Origin.Incident
