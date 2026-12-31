import Protagonist.ModuleLivingWrite

/-! 从实际评估的角色格逐格恢复展示位置与死者。死者总有展示键，
    这一步需要可达位置不变量以及直接移动保持键集。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Deal Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Event.Evidence Joint.Plot
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

structure Sites (r : Row) (p : Panel) : Prop where
  places : ∀ a z, p.places.lookup a = some z ↔ ShownAt r a z
  placeKeys : (p.places.map Prod.fst).Nodup
  dead : ∀ a, a ∈ p.dead ↔ V.key "卡" a ∈ Invariant.items r "dead"
  dead_unique : p.dead.Nodup

structure Posted (r : Row) (xs : Grid) : Prop where
  person : headed xs "角色" 2
  place : ∀ a z, (∃ flag, value xs ["角色",a] = [z,flag]) ↔ ShownAt r a z
  status : ∀ a, (∃ z, value xs ["角色",a] = [z,"死"]) ↔ V.key "卡" a ∈ Invariant.items r "dead"

theorem displayed_both {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Rule.Space.Safety.Covers Round.program.schema (side snap w))
    (unique : Invariant.uniqueKeys (shown (side snap w))) (a z flag : String) :
    value xs ["角色",a] = [z,flag] ↔ ShownAt (side snap w) a z ∧
    flag = (if V.key "卡" a ∈ Invariant.items (side snap w) "dead" then "死" else "活") := by
  have read := location_cells avail display full ["角色",a]
  constructor
  · intro hit
    obtain ⟨b,t,inside,eq⟩ := (read _ rfl).mp (value_to_mem hit (by simp))
    simp only [nameRow,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at eq
    obtain ⟨rfl,rfl,ok⟩ := eq
    exact ⟨inside,ok⟩
  · rintro ⟨here,rfl⟩
    apply value_of ((read _ rfl).mpr ⟨a,z,here,rfl⟩)
    intro u mem
    obtain ⟨b,t,present,eq⟩ := (read _ rfl).mp mem
    simp only [nameRow,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have same := Position.identical unique here present rfl
    cases same
    rfl

theorem key_displayed {j first s a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s)
    (mem : V.key "卡" a ∈ Invariant.located s.now) :
    ∃ z, ShownAt s.now a z := by
  rw [← shown_keys init reach] at mem
  obtain ⟨e,h,eq⟩ := List.mem_map.mp mem
  have typed := (displayed_src (lib:=[]) (snap:=snapshot s) (w:=.now)
    (by decide) (Invariant.reachable_layout init reach).1.1).2
  obtain ⟨_,_,rfl,l,r⟩ := typed_pair (typed _ h)
  obtain ⟨_,rfl⟩ := typed_key r
  change _ = V.key "卡" a at eq
  simp only [Invariant.key] at eq
  cases eq
  exact ⟨_,h⟩

theorem posted_display {j first s snap w xs}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s)
    (avail : w ≠ Rule.View.past) (display : Display snap w xs)
    (same : side snap w = s.now) : Posted s.now xs := by
  have full : Rule.Space.Safety.Covers Round.program.schema (side snap w) :=
    same.symm ▸ (Invariant.reachable_layout init reach).1.1
  have unique : Invariant.uniqueKeys (shown (side snap w)) := by
    rw [same]
    exact shown_unique (Position.reachable_position init reach)
      (settled_reach Invariant.installed_verify init reach).1
  have both := displayed_both avail display full unique
  rw [same] at both
  refine ⟨(grid_actual init reach avail display same).person,?_,?_⟩
  · intro a z
    simp only [both,exists_and_left,exists_eq,and_true]
  · intro a
    constructor
    · rintro ⟨z,hit⟩
      have f := ((both a z "死").mp hit).2
      by_cases dead : V.key "卡" a ∈ Invariant.items s.now "dead"
      · exact dead
      rw [if_neg dead] at f
      contradiction
    · intro mem
      obtain ⟨z,here⟩ := key_displayed init reach ((Position.reachable_position init reach).gone _ mem)
      exact ⟨z,(both _ _ _).mpr ⟨here,(if_pos mem).symm⟩⟩

theorem Sites.step {r t p xs ys ks} (old : Sites r p)
    (left : Posted r xs) (right : Posted t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) :
    Sites t ((changedRows xs ys ks).foldl Panel.write p) := by
  have clean : Distinct p := ⟨old.placeKeys,old.dead_unique⟩
  have done := clean.apply (changedRows xs ys ks)
  have entry (a : String) := write_entry (a:=a) keys left.person right.person clean
    ⟨fun z => (old.places a z).trans (left.place a z).symm,
     (old.dead a).trans (left.status a).symm⟩
  exact ⟨fun a z => ((entry a).1 z).trans (right.place a z),done.1,
    fun a => (entry a).2.trans (right.status a),done.2⟩

end Joint.ModuleSupport.Delta
