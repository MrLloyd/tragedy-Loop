import Protagonist.FourthReady
import Protagonist.ModuleIncidentOpening
import Protagonist.ModuleIncidentFake
import Protagonist.ModuleRoundStart
import Protagonist.ModuleEndAll
import Protagonist.ModuleEventAreaRead
import Protagonist.ModuleEventFailureSection
import Protagonist.ModuleEventFool
import Protagonist.ModuleHeaderCount
import Protagonist.ModuleCover
import Protagonist.ModuleLetterComplete
import Protagonist.ModulePlacedBoth
import Protagonist.ModuleNoticeIdentity

/-! 制作页的行、字面值、首个授权列与正式原史共用同一组实参。
    每类读取只需证明本类语义；其余表、装载、投影、地址和重读在这里统一接入。 -/
namespace Joint.Fourth
open Lean Rule Machine CastStage EntrySources Session SlotRelation
open ModuleSupport ModuleSupport.Origins
set_option maxRecDepth 22000
set_option maxHeartbeats 1650000

structure Reading (q : Query) (j : Json) (root t : State) (ls : List Label) (v : Joint.View)
    (b : Seed) (g : Input) (d : Digits) : Prop where
  cols : ∃ vs, q.target = v :: vs
  seat : v.seat ∈ Delta.who
  player : v.seat ≠ "J"
  other : q.header.m ≠ "FS"
  mode : b.m = q.header.m
  count : b.loops = q.header.loops
  plan : ∃ p ∈ Make.structures b.m, Make.loadSlots b.m p = .ok g.p
  digits : ∃ cap i, Decoded b g cap i d
  text : d.json b g = j
  start : Start q (d.json b g) root
  run : replay Round.program root ls = .ok t
  hit : exactView q.target t = true

variable {q : Query} {j : Json} {root t : State} {ls : List Label} {v : Joint.View}
  {b : Seed} {g : Input} {d : Digits} {s : Session} {o : Joint.Origin}

theorem Reading.loaded (h : Reading q j root t ls v b g d) :
    ∃ p, Make.loadSlots b.m p = .ok g.p := by
  obtain ⟨p,_,load⟩ := h.plan
  exact ⟨_,load⟩

theorem Reading.tables (h : Reading q j root t ls v b g d) :
    ObservationSupport g d (Session.observations q) := by
  obtain ⟨_,_,dec⟩ := h.digits
  obtain ⟨_,cols⟩ := h.cols
  apply keep_from_local cols h.start h.run h.hit h.other dec
  refine ⟨(Real.cast dec h.start).cover,?_,?_,
    fun _ mem => Delta.end_ok cols dec h.start h.loaded (replay_reach h.run) h.other mem,
    fun _ mem => Delta.StartRound.start_complete cols dec h.start h.run h.hit h.other mem⟩
  · intro r mem
    have identity := Notice.Use.identity_rows cols dec h.start h.loaded h.seat (replay_reach h.run) h.other
    refine ⟨identity _ mem,Delta.placement_complete dec h.start h.loaded
      (replay_reach h.run) h.other (Notice.Use.key_pair dec h.start h.loaded h.seat
        (replay_reach h.run) h.other) identity mem,?_⟩
    by_cases ll : b.m = "LL"
    · exact Letters.complete dec h.start ll h.seat (replay_reach h.run) mem
    rw [LettersOK,if_pos (show (exactScope b g d).m != "LL" by
      exact bne_iff_ne.mpr ll)]
    trivial
  · intro e mem note key actor line
    have reach := replay_reach h.run
    have openingRow := ModuleSupport.Origin.Incident.opening_true dec h.start h.loaded reach mem h.player line
    have fake := ModuleSupport.Origin.Incident.fake_true dec h.start reach mem h.other line
    exact ⟨⟨⟨⟨openingRow,fun _ hit => ModuleSupport.Origin.Track.area_batch dec h.start h.loaded
      reach mem line hit⟩,Delta.EventFailure.complete dec h.start reach mem line⟩,
      ModuleSupport.Origin.Track.fool_result dec h.start h.loaded reach mem line⟩,fake⟩

theorem all_origin {cap i} (h : Issued s) (whereAt : Revisit s o)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView s.plan.q.target t = true) :
    selectCandidate s.plan.q o cap i = some (some j) ↔
      (o.plan.family (atCap o cap)).get i = some j := by
  by_cases fs : s.plan.q.header.m = "FS"
  · exact fs_origin h whereAt fs init run hit
  obtain ⟨v,vs,cols,seat⟩ := h.first
  refine ⟨select_sound,fun got => selection init (Receipt.necessary init run hit) ⟨got,?_⟩⟩
  intro p k pos d dec same
  have start : Start s.plan.q (d.json o.plan.seed p.input) root := same.symm ▸ init
  have full : Reading s.plan.q j root t ls v o.plan.seed p.input d :=
    ⟨⟨vs,cols⟩,seat,CastStage.no_author h _ (by simp [cols]),fs,(Calendar.agreement cols start dec).1,Calendar.count cols start dec,
      at_panel (whereAt.built h) pos,
      ⟨_,_,dec⟩,same,start,run,hit⟩
  exact full.tables

theorem Ready.generated_page (h : Ready s) {page pos u}
    (next : Next s page pos) (hf : page.turn % 3 ≠ 2)
    (origin : OnPage page j)
    (parsed : Json.parse j.compress = .ok u) (read : Casting.decode j = Casting.decode u)
    (history : OriginalHistory s.plan.q j.compress ls) :
    ∃ r, Delivered s (ticketAt s.plan.q page j pos) u r := by
  obtain ⟨r,z,init,run,hit⟩ := (original_wire h.issued parsed read).mp history
  have chosen := (all_origin h.issued next.at_slot.1 init run hit
    (cap:=(axis page).cap) (i:=(axis page).page)).mpr origin
  exact ⟨_,h.execute (next.at_slot.2.trans (send hf chosen))
    parsed ((start_transfer h.issued read).mp init)⟩

end Joint.Fourth
