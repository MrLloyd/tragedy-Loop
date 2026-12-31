import Protagonist.FourthSelection

/-! 当前、旧版、临查和任意中间时点。按实际发票分三种情形。
    先核实初态的许可、缓存来源和域，再逐票读出相同写法上的所有停点。 -/
namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources ScheduleProtocol
set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

theorem loaded_row {m : String} {ps qs : List Structure}
    (e : ps.mapM (Make.loadSlots m) = .ok qs) {a} (mem : a ∈ qs) :
    ∃ p ∈ ps, Make.loadSlots m p = .ok a := by
  induction ps generalizing qs with
  | nil => cases e; cases mem
  | cons p ps ih =>
    rw [List.mapM_cons] at e
    obtain ⟨q,left,next⟩ := SlotBridge.bindOK.mp e
    obtain ⟨_,right,eq⟩ := SlotBridge.bindOK.mp next
    cases eq
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨p,List.mem_cons_self,left⟩
    obtain ⟨b,m,ok⟩ := ih right more
    exact ⟨b,List.mem_cons_of_mem _ m,ok⟩

theorem at_panel {plan : Plan} {p : Panel} {c i k}
    (built : Built plan) (pos : atPage (plan.panels c) i = some (p,k)) :
    ∃ a ∈ Make.structures plan.seed.m, Make.loadSlots plan.seed.m a = .ok p.input.p := by
  have mem := panel_plan (located pos)
  rcases built with ⟨q,made⟩|blank
  · unfold makePlan at made
    obtain ⟨ps,prep,eq⟩ := SlotBridge.bindOK.mp made
    cases eq
    apply loaded_row prep
    dsimp only at mem
    split at mem
    · exact mem
    · rcases List.mem_append.mp mem with a|b
      · exact (List.mem_filter.mp a).1
      · exact (List.mem_filter.mp b).1
  · rw [blank] at mem; cases mem

structure Ready (s : Session) : Prop where
  issued : Issued s
  live : EntryCoverage.Live s

variable {s t u : Session} {j : Json} {root : State} {k : Ticket}

theorem fed {lines} (session : EntryCoverage.feed none lines = some s) : Ready s :=
  ⟨EntrySources.actual session,
    EntryCoverage.requests (m := none) (by intro t h; contradiction) lines s session⟩

theorem temporary {q ver line} (opened : Session.start q ver [] = .ok s)
    (authorized : installGrant line s = .ok t) : Ready t :=
  ⟨installed opened authorized,EntryCoverage.fresh (grant_fresh (start_fresh opened) authorized)⟩

theorem Ready.append (h : Ready s) (f : Fresh t) (e : s.resume t = .ok u) : Ready u :=
  ⟨h.issued.resume (EntrySources.fresh f) e,EntryCoverage.resumed h.live f e⟩

theorem Ready.inside (h : Ready s) (ok : s.reason = none) (n : Nat) :
    ∃ t, s.advance n = .ok t ∧ Ready t ∧ t.reason = none ∧ t.plan = s.plan := by
  obtain ⟨t,eq,covered,plan,_⟩ := advance_ok (h.live.2 ok) n
  exact ⟨_,eq,⟨h.issued.advance eq,covered.store,fun _ => covered⟩,covered.ready,plan⟩

def Delivered (s : Session) (k : Ticket) (j : Json) (root : State) :=
  s.pick = .ticket k ∧
  ∃ tab, s.one = .ok (s.accept (finish s.plan.q k.w j (generated s k root)) tab) ∧
    tab.decks = saveDeck s.table.decks k.w (generated s k root) ∧
    (∀ ls, OriginalHistory s.plan.q k.w ls ↔
      ∃ u, AtStop s.plan.q k.w j (generated s k root) u ls)

theorem Ready.execute (h : Ready s) (picked : s.pick = .ticket k)
    (parse : Json.parse k.w = .ok j) (init : Start s.plan.q j root) : Delivered s k j root := by
  refine ⟨picked,?_⟩
  rw [Session.one,picked]
  exact EntrySources.ticket h.live.1 parse init

theorem Ready.priority (h : Ready s) {w rest} (first : s.prior = w :: rest)
    (parse : Json.parse w = .ok j) (init : Start s.plan.q j root) :
    Delivered s ⟨w,true,s.plan.q.budget 0,⟨.prior,s.table.consumed,[]⟩⟩ j root :=
  h.execute (by rw [pick,first]) parse init

def rawTicket (page : Recheck) (pos : StepReuse.Address) : Ticket :=
  let a := diagonal (page.turn / 3)
  let b := diagonal a.cap
  ⟨writing b.cap a.page,false,b.page,pos⟩

theorem Ready.original (h : Ready s) {page pos} (next : Next s page pos)
    (raw : page.turn % 3 = 2) (parse : Json.parse (rawTicket page pos).w = .ok j)
    (init : Start s.plan.q j root) : Delivered s (rawTicket page pos) j root :=
  h.execute (next.at_slot.2.trans (raw_page raw)) parse init

theorem Ready.fs (h : Ready s) {page pos v ls}
    (next : Next s page pos) (hf : page.turn % 3 ≠ 2)
    (origin : OnPage page j) (fs : s.plan.q.header.m = "FS")
    (parsed : Json.parse j.compress = .ok v) (read : Casting.decode j = Casting.decode v)
    (history : OriginalHistory s.plan.q j.compress ls) :
    ∃ r, Delivered s (ticketAt s.plan.q page j pos) v r := by
  obtain ⟨r,t,init,run,hit⟩ := (original_wire h.issued parsed read).mp history
  exact ⟨_,h.execute (fs_ticket h.issued next hf origin fs init run hit)
    parsed ((start_transfer h.issued read).mp init)⟩

end Joint.Fourth
