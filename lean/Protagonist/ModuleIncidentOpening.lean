import Protagonist.ModuleIncidentZone
import Protagonist.ModuleIncidentExitEleven

/-! 逐预定项证明公告、正文、阶段出口与区域主死等守卫，在同一真实制作行和原历史上同时成立。 -/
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

theorem static_body (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (yes : e.announced = true) (k : Keyed d e key)
    (empty : (simpleEffect key).attachments = .empty .seq placeT) :
    (e.body.any fun r => r.spent || r.hasDeath) = false ∧
    (e.body.any fun r => r.post.places.any fun (a,z) => r.prior.zone a != z) = false ∧
    (e.body.filter fun r => r.post.attached != r.prior.attached).isEmpty = true ∧
    e.has "揭示" = false := by
  refine ⟨List.any_eq_false.mpr ?_,List.any_eq_false.mpr ?_,
    List.isEmpty_iff.mpr (List.filter_eq_nil_iff.mpr ?_),no_reveal dec init reach mem k⟩
  · intro r inside paid
    exact no_paid init dec reach mem k ⟨inside,by rw [Bool.or_comm];exact paid⟩
  · intro r inside moved
    obtain ⟨⟨a,zone⟩,found,ne⟩ := List.any_eq_true.mp moved
    exact bne_iff_ne.mp ne (same_place dec init reach mem k inside a zone found)
  intro r inside changed
  obtain ⟨_,bad,_⟩ := body_attachment dec init reach mem yes
    (names:=[]) (.inr ⟨rfl,key,k,empty⟩) inside (bne_iff_ne.mp changed)
  contradiction

theorem no_block (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (k : Keyed d e "") :
    (e.body.filter (·.kind == "封锁")).isEmpty = true := by
  refine List.isEmpty_iff.mpr (List.filter_eq_nil_iff.mpr ?_)
  intro r inside tag
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,absurd,_⟩ :=
    block_source dec init reach mem inside (beq_iff_eq.mp tag) k
  exact absurd rfl

theorem opening_true (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events) (player : v.seat ≠ "J")
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    opening (exactScope z g d) e ⟨key,actor⟩ = true := by
  rw [opening]
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨verified_entry init dec loaded reach mem line,?_⟩,?_⟩,hero_true dec init loaded reach mem line⟩
  · split
    · rename_i success
      obtain ⟨mc,yes⟩ := Bool.and_eq_true_iff.mp success
      exact intro_MC dec init reach mem player line (beq_iff_eq.mp mc) yes
    rfl
  split
  · rfl
  rename_i active
  have yes : e.announced = true := by simpa using active
  split
  · rename_i cat
    have k : Keyed d e "" := ⟨by decide,.inl ⟨rfl,note,key,by rw [line,beq_iff_eq.mp cat]⟩⟩
    obtain ⟨a,b,c,d⟩ := static_body dec init reach mem yes k rfl
    rw [a,b,c,no_block dec init reach mem k,d];rfl
  rename_i no
  have notCat : actor ≠ "黑猫" := fun eq => no (beq_iff_eq.mpr eq)
  split
  · rename_i fake
    cases beq_iff_eq.mp fake
    have k : Keyed d e "MZ.E3" := ⟨by decide,.inr ⟨_,_,line⟩⟩
    obtain ⟨a,b,c,h⟩ := static_body dec init reach mem yes k rfl
    have same : (e.body.any fun r => r.post.counters != r.prior.counters) = false := by
      apply List.any_eq_false.mpr
      intro r inside different
      exact bne_iff_ne.mp different (fake_counters dec init reach mem k (fake_mode dec line) inside)
    rw [a,b,c,h,same];rfl
  split
  · rename_i silver
    cases beq_iff_eq.mp silver
    exact silver_exit dec init loaded reach mem line yes notCat
  split
  · rename_i lock
    cases beq_iff_eq.mp lock
    apply List.all_eq_true.mpr
    intro r hit
    obtain ⟨inside,tag⟩ := List.mem_filter.mp hit
    exact block_zone dec init loaded reach mem line inside (beq_iff_eq.mp tag)
  split
  · rename_i crowd
    cases beq_iff_eq.mp crowd
    apply List.all_eq_true.mpr
    intro r hit
    obtain ⟨inside,changed⟩ := List.mem_filter.mp hit
    have aimed : BodyTargets d e [actor] := .inl ⟨_,_,_,line,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨x,one,gain⟩ := body_attachment dec init reach mem yes aimed inside (bne_iff_ne.mp changed)
    cases List.mem_singleton.mp one
    exact decide_eq_true gain
  split
  · rename_i card
    apply List.all_eq_true.mpr
    intro r hit
    obtain ⟨inside,changed⟩ := List.mem_filter.mp hit
    have aimed : BodyTargets d e (Item.mk key actor).names :=
      .inl ⟨_,_,_,line,.inr ⟨List.contains_iff_mem.mp card,rfl⟩⟩
    obtain ⟨x,one,gain⟩ := body_attachment dec init reach mem yes aimed inside (bne_iff_ne.mp changed)
    exact List.any_eq_true.mpr ⟨_,one,decide_eq_true gain⟩
  split
  · rename_i word
    have confession : Track.Confessor key := by
      simpa [Track.Confessor,or_comm] using word
    apply List.all_eq_true.mpr
    intro r hit
    obtain ⟨inside,tag⟩ := List.mem_filter.mp hit
    exact by_confession dec init reach mem line confession inside (beq_iff_eq.mp tag)
  split
  · exact area_true dec init loaded reach mem line ‹_›
  rfl

end Joint.ModuleSupport.Origin.Incident
