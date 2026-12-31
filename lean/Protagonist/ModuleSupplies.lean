import Protagonist.ModuleSupplyPanel

/-! 每个已达正式步同步公开槽、实物与附着。不依据未授权列补格。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Deal Rule.Space.Safety Rule.Event.Evidence Rule.Ledger
  Joint.Plot Origin
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

structure Supplies (r : Row) (p : Panel) : Prop where
  count : ∀ a k vals, r.lookup "tokens" = some (cells vals) →
    p.count a k = Ledger.measure (a,k) vals
  meter : p.meter = gauge r
  attached : ∀ a, (p.attached.lookup a).getD 0 = hosts r a
  positive : Positive p

theorem Supplies.at_host {r p} (h : Supplies r p) (a : String) (n : Nat) :
    (a,n) ∈ p.attached ↔ 0 < n ∧ hosts r a = n := by
  rw [h.positive.2.lookup,h.attached]

theorem Supplies.at_token {r p} (h : Supplies r p) (a k : String) (n : Nat) {vals}
    (actual : r.lookup "tokens" = some (cells vals)) :
    ((a,k),n) ∈ p.counters ↔ 0 < n ∧ Ledger.measure (a,k) vals = n := by
  rw [h.positive.1.lookup,← h.count _ _ _ actual]
  rfl

theorem quoted_head (n : Nat) : quoted n = [(quoted n).headD "撤下"] := by
  unfold quoted;split <;> rfl

theorem quoted_equal {a b} (same : quoted a = quoted b) : a = b := by
  rw [← counter_read a,same,counter_read]

theorem Supplies.step {r t p xs ys ks} (old : Supplies r p)
    (left : Stored r xs) (right : Stored t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (ready : Rule.Ledger.Ready r) :
    Supplies t ((changedRows xs ys ks).foldl Panel.write p) := by
  refine ⟨?_,?_,?_,old.positive.all _⟩
  · intro a k vals actual
    refine write_cell keys (key:=["实物",a,k]) (tag:="实物") rfl (by decide) (by decide)
      left.token right.token (fun p => p.count a k = Ledger.measure (a,k) vals) ?_ ?_ p ?_
    · intro b row other kept
      exact (aside_counter a k b row other).trans kept
    · intro b
      rw [report,right.counter a k vals actual,quoted_head]
      exact (count_here b.counters (a,k) (((quoted _).headD "撤下").toNat?.getD 0)).trans (counter_read _)
    · intro equal
      obtain ⟨v,look,_⟩ := ready
      rw [left.counter a k _ look,right.counter a k _ actual] at equal
      exact (old.count a k _ look).trans (quoted_equal equal)
  · obtain ⟨l,mem,previous⟩ := left.meter
    obtain ⟨u,found,post⟩ := right.meter
    refine write_cell keys (key:=["槽"]) (tag:="槽") rfl (by decide) (by decide)
      left.slot right.slot (fun p => p.meter = gauge t) ?_ ?_ p ?_
    · intro b row other kept
      exact (aside_meter b row other).trans kept
    · intro b
      rw [report,found]
      exact post
    · intro equal
      rw [mem,found] at equal
      cases List.cons.inj equal |>.1
      exact old.meter.trans (previous.symm.trans post)
  · intro a
    refine write_cell keys (key:=["附着",a]) (tag:="附着") rfl (by decide) (by decide)
      left.item right.item (fun p => (p.attached.lookup a).getD 0 = hosts t a) ?_ ?_ p ?_
    · intro b row other kept
      rw [aside_attached _ _ _ other]
      exact kept
    · intro b
      rw [report,right.attached,quoted_head]
      exact (count_here b.attached a (((quoted _).headD "撤下").toNat?.getD 0)).trans (counter_read _)
    · intro equal
      rw [left.attached,right.attached] at equal
      exact (old.attached a).trans (quoted_equal equal)


open Rule.Casting Rule.Space Rule.Space.Cost Rule.Deal.Evidence

def firstGauge := pureDef "G5.初槽" (.opt .nat) initialMeter

theorem gaugeLink : locate firstGauge.key Round.program.library =
    some (firstGauge,suffix Round.program.library firstGauge.key) := rfl

theorem starts_zero {j first} (init : Flow.beginGame Round.program Round.extra j = .ok first) :
    gauge first.now = 0 := by
  unfold Flow.beginGame at init
  obtain ⟨r,_,init⟩ := ok_bind init
  obtain ⟨vals,writes,init⟩ := ok_bind init
  obtain ⟨out,put,init⟩ := ok_bind init
  cases init
  rw [initialWrites,List.mapM_cons] at writes
  obtain ⟨_,ready,writes⟩ := ok_bind writes
  obtain ⟨_,_,writes⟩ := ok_bind writes
  cases writes
  obtain ⟨_,_,ready⟩ := ok_bind ready
  obtain ⟨v,e,d⟩ := ok_bind ready
  cases d
  obtain ⟨_,_,formed⟩ := Event.Bound.call_result gaugeLink e
  have value : out.now.lookup "meter" = some v := install_present put (List.mem_cons_self ..)
  change gauge out.now = 0
  rw [gauge,value]
  change eval _ _ _ initialMeter = .ok v at formed
  rcases Event.Bound.cond_result formed with yes|no
  · rw [eval.eq_4,E.n,eval.eq_1] at yes
    cases yes
    rfl
  · rw [eval.eq_1] at no
    cases no
    rfl

theorem Supplies.initial {j first}
    (init : Flow.beginGame Round.program Round.extra j = .ok first) : Supplies first.now {} := by
  refine ⟨?_,(starts_zero init).symm,?_,?_,?_⟩
  · intro a k vals actual
    have nil : first.now.lookup "tokens" = some (cells []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    rw [nil] at actual
    cases injective.mp (Option.some.inj actual)
    rfl
  · intro a
    have nil : first.now.lookup "attached" = some (.many .seq placeT []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    simp [hosts,Invariant.items,nil]
  all_goals exact ⟨List.nodup_nil,by simp⟩

theorem Supplies.after {j first s t l a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s) (edge : Rule.Machine.step Round.program s l = .ok t)
    (seat : a ∈ who) (safe : Intact first) (old : Supplies s.now (Received s a)) :
    Supplies t.now (Received t a) := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨x,y,k,pre,tail,before,after,keys,q1,q2,eq⟩ := displayed h init reach a
  have next : post.now = t.now := (congrArg State.now (h.recorded ran)).symm
  have moved : visible t a = visible s a ++ col a ms := by
    rw [h.recorded ran,visible_record];rfl
  have left := stored_display init reach (by decide) before h.frozen.2.2.1
  have right := stored_display init (Reach.extend reach edge) (by decide) after next
  have updated := old.step left right keys (reachable_stock init reach)
  have cx := safe reach norm lab h _ _ (by decide) before
  have cy := safe reach norm lab h _ _ (by decide) after
  rw [Received,moved,List.foldl_append,eq]
  rcases report_shape seat (plain_intact keys cx cy) with ⟨nil,none⟩|⟨args,one,rows⟩
  · rw [nil,List.append_nil,List.foldl_append,q1.fold,q2.fold]
    rw [none] at updated
    exact updated
  · rw [one,List.append_assoc,List.singleton_append,List.foldl_append,q1.fold,List.foldl_cons,q2.fold]
    rw [← rows] at updated
    exact updated

theorem Supplies.reachable {j first s a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first) (reach : Reach Round.program first s)
    (seat : a ∈ who) (safe : Intact first) : Supplies s.now (Received s a) := by
  induction reach with
  | initial =>
    have empty : visible first a = [] := by simp [visible,(Finale.initial_control init).1]
    rw [Received,empty]
    exact Supplies.initial init
  | extend prev last ih => exact ih.after init prev last seat safe

end Joint.ModuleSupport.Delta
