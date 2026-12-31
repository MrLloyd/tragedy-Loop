import Protagonist.CastTransfer
import Protagonist.ModuleIntact
import Protagonist.IntervalComplete

/-! 同一串、同一整史在单张实际票上的去向。这里不需要假设后面还有 U 票。
    在标记为暂缓的叶上也保留当次没有访问的真实标签和全部后继。 -/
namespace Joint.EntrySources
open Lean Rule Machine Session ScheduleProtocol
variable {s t a b : Session} {k : Ticket} {root u : State} {j : Json}

theorem installed {q ver line} (opened : Session.start q ver [] = .ok a)
    (authorized : installGrant line a = .ok b) : Issued b :=
  fresh (grant_fresh (start_fresh opened) authorized)

theorem temporary {q ver line n out}
    (opened : Session.start q ver [] = .ok a) (authorized : installGrant line a = .ok b)
    (work : b.run n = .ok (t,out)) : Issued t :=
  (installed opened authorized).run work

theorem temporary_append {q ver line n out base}
    (old : Issued s) (opened : Session.start q ver [] = .ok a)
    (authorized : installGrant line a = .ok b)
    (resume : s.resume b = .ok base) (work : base.run n = .ok (t,out)) : Issued t :=
  (old.resume (installed opened authorized) resume).run work

theorem accepted (parsed : Json.parse k.w = .ok j) (init : Start s.plan.q j root) :
    s.rootChoice k = .inr (Init.fetch k.w s.table.entries) := by
  rcases rootChoice_spec s k with ⟨_,_,bad,_⟩|good
  · rw [parsed,RawSupport.original init] at bad
    contradiction
  · exact good

def generated (s : Session) (k : Ticket) (root : State) :=
  Frontier.pump k.fast s.plan.q.target k.depth (startDeck s.table.decks k.w root)

def AtStop (q : Query) (w : String) (j : Json) (d : Frontier.Deck)
    (u : State) (ls : List Label) : Prop :=
  u.log.map Event.label = ls ∧
  (Hit.mk w j u ∈ finish q w j d ∨ Frontier.Good.Residual d u ∧ exactView q.target u = true)

theorem stop_iff {d} {ls : List Label} {q : Query} {w : String}
    (init : Start q j root) (good : Frontier.Good j root d) :
    AtStop q w j d u ls ↔ replay Round.program root ls = .ok u ∧ exactView q.target u = true := by
  have found : Hit.mk w j u ∈ finish q w j d ↔ u ∈ d.states ∧ exactView q.target u = true := by
    simp [finish,Frontier.Deck.mem_ordered]
  rw [AtStop,found,← or_and_right,← good.partition]
  constructor
  · rintro ⟨rfl,path,view⟩
    obtain ⟨r,run⟩ := reach_replay path
    exact ⟨by rw [restore_path init run]; exact run,view⟩
  · rintro ⟨run,view⟩
    exact ⟨restore_path init run,replay_reach run,view⟩

theorem ticket (base : Stored s.table.decks) (parsed : Json.parse k.w = .ok j)
    (init : Start s.plan.q j root) :
    ∃ tab, s.visit k = .ok (s.accept (finish s.plan.q k.w j (generated s k root)) tab) ∧
      tab.decks = saveDeck s.table.decks k.w (generated s k root) ∧
      (∀ ls, OriginalHistory s.plan.q k.w ls ↔
        ∃ u, AtStop s.plan.q k.w j (generated s k root) u ls) := by
  have good : Frontier.Good j root (generated s k root) :=
    (base _ _ _ parsed init.1).pump_good _ _ _
  unfold generated at *
  simp only [visit,accepted parsed init,Init.fetch_eq,parsed,Except.map,start_iff.mpr init,
    (Frontier.runPump _ _ _ _ _ _ _).property.1,good.total,Bool.false_eq_true,if_false]
  refine ⟨_,rfl,rfl,fun ls => ?_⟩
  simp only [OriginalHistory,parsed,Except.ok.injEq,stop_iff init good]
  constructor
  · rintro ⟨_,r,v,rfl,start,path,hit⟩
    have eq := start.1.symm.trans init.1
    cases eq
    exact ⟨v,path,hit⟩
  · rintro ⟨v,path,hit⟩
    exact ⟨_,_,_,rfl,init,path,hit⟩

theorem one {lines} (session : EntryCoverage.feed none lines = some s)
    (pick : s.pick = .ticket k) (parsed : Json.parse k.w = .ok j) (init : Start s.plan.q j root) :
    ∃ tab, s.one = .ok (s.accept (finish s.plan.q k.w j (generated s k root)) tab) ∧
      tab.decks = saveDeck s.table.decks k.w (generated s k root) ∧
      (∀ ls, OriginalHistory s.plan.q k.w ls ↔
        ∃ u, AtStop s.plan.q k.w j (generated s k root) u ls) := by
  rw [Session.one,pick]
  exact ticket (EntryCoverage.requests (m := none) (by intro t h; contradiction) lines s session).1
    parsed init

end Joint.EntrySources
