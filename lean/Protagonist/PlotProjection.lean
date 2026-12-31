import Protagonist.PlotGridWrite
import Protagonist.ModuleClockFlow

/-! 同一正式 F4 表的各列与原状态对照。显示地址与查询地址使用全部字段。 -/
namespace Joint.Plot
open Rule Rule.Machine Rule.Space.Safety Rule.Deal Rule.Ledger
open Joint.ModuleSupport.Delta
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000

structure GridAt (r : Row) (xs : Grid) : Prop where
  time : ∀ {c d p}, Time r c d p → Timed xs c d p
  token : headed xs "实物" 3
  amount : ∀ z vals, r.lookup "tokens" = some (cells vals) →
    value xs ["实物",z,"密"] = quoted (Ledger.measure (z,"密") vals)
  person : headed xs "角色" 2
  live : ∀ a z, value xs ["角色",a] = [z,"活"] ↔ ShownAt r a z ∧
    V.key "卡" a ∉ Invariant.items r "dead"
  item : headed xs "附着" 2
  extra : ∀ a, a ≠ "库存" → (V.key "位置" a ∈ Invariant.items r "attached" ↔
    ∃ n, 0 < n ∧ value xs ["附着",a] = [toString n])
  area : headed xs "领地" 1
  land : ∀ z ∈ boardNames, value xs ["领地"] = [z] ↔
    r.lookup "territory" = some (.just (.key "区域" z))

theorem value_to_mem {xs : Grid} {k u} (hit : value xs k = u) (notNil : u ≠ ["撤下"]) :
    (k,u) ∈ xs := by
  rw [← hit]
  exact (value_mem xs k ["撤下"]).resolve_left (fun h => notNil (hit.symm.trans h))

theorem absent_nat : "撤下".toNat? = none := by
  rw [String.toNat?,String.isNat,String.all,String.any,String.anyAux.eq_1,
    dif_pos (by decide : (0 : String.Pos) < "撤下".endPos)]
  rfl

theorem num_ok {n : Nat} : [toString n] ≠ ["撤下"] := by
  intro eq
  have gone := congrArg String.toNat? (List.cons.inj eq).1
  rw [ModuleSupport.decimal_index] at gone
  rw [absent_nat] at gone
  cases gone

theorem shown_unique {r : Row} (pos : Invariant.Position r)
    (pending : Invariant.uniqueKeys (Invariant.items r "settledLoc")) :
    Invariant.uniqueKeys (shown r) := by
  unfold shown
  split
  · exact pos.single
  · exact pending

theorem display_live {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Covers Round.program.schema (side snap w))
    (unique : Invariant.uniqueKeys (shown (side snap w))) (a z : String) :
    value xs ["角色",a] = [z,"活"] ↔ ShownAt (side snap w) a z ∧
    V.key "卡" a ∉ Invariant.items (side snap w) "dead" := by
  have read := location_cells avail display full ["角色",a]
  constructor
  · intro hit
    obtain ⟨b,t,inside,eq⟩ := (read _ rfl).mp (value_to_mem hit (by simp))
    simp only [nameRow,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at eq
    obtain ⟨rfl,rfl,ok⟩ := eq
    exact ⟨inside,fun dead => by rw [if_pos dead] at ok;exact (by decide : "活" ≠ "死") ok⟩
  · rintro ⟨here,alive⟩
    apply value_of
    · exact (read _ rfl).mpr ⟨a,z,here,by simp [nameRow,alive]⟩
    intro u mem
    obtain ⟨b,t,present,eq⟩ := (read _ rfl).mp mem
    simp only [nameRow,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have same := Position.identical unique here present rfl
    cases same
    simp [alive]

theorem display_extra {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Covers Round.program.schema (side snap w))
    (a : String) (ne : a ≠ "库存") :
    V.key "位置" a ∈ Invariant.items (side snap w) "attached" ↔
    ∃ n, 0 < n ∧ value xs ["附着",a] = [toString n] := by
  have read := extra_cells avail display full ["附着",a]
  constructor
  · intro m
    refine ⟨_,List.count_pos_iff.mpr m,value_of ((read _ rfl).mpr ⟨a,m,ne,rfl⟩) ?_⟩
    intro u mem
    obtain ⟨_,_,_,eq⟩ := (read _ rfl).mp mem
    simp only [extraRow,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  · rintro ⟨n,_,eq⟩
    obtain ⟨b,m,_,same⟩ := (read _ rfl).mp (value_to_mem eq num_ok)
    have ag : a = b := (List.cons.inj (List.cons.inj (Prod.mk.inj same).1).2).1
    exact ag.symm ▸ m

theorem display_land {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Covers Round.program.schema (side snap w))
    (z : String) (ok : z ∈ boardNames) : value xs ["领地"] = [z] ↔
    (side snap w).lookup "territory" = some (.just (.key "区域" z)) := by
  have read := area_cells avail display full ["领地"]
  constructor
  · intro hit
    have live : [z] ≠ ["撤下"] := fun eq => (by decide : "撤下" ∉ boardNames) ((List.cons.inj eq).1 ▸ ok)
    obtain ⟨p,found,eq⟩ := (read _ rfl).mp (value_to_mem hit live)
    cases eq
    exact found
  · intro actual
    apply value_of ((read _ rfl).mpr ⟨z,actual,rfl⟩)
    intro u m
    obtain ⟨p,other,eq⟩ := (read _ rfl).mp m
    rw [actual] at other
    cases other
    exact (Prod.mk.inj eq).2

theorem grid_actual {c first s snap w xs}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (avail : w ≠ Rule.View.past) (display : Display snap w xs)
    (same : side snap w = s.now) : GridAt s.now xs := by
  have full : Covers Round.program.schema (side snap w) :=
    same.symm ▸ (Invariant.reachable_layout init reach).1.1
  have unique : Invariant.uniqueKeys (shown (side snap w)) := by
    rw [same]
    exact shown_unique (Position.reachable_position init reach)
      (settled_reach Invariant.installed_verify init reach).1
  obtain ⟨vals,lookup,good⟩ : Ready (side snap w) := same.symm ▸ reachable_stock init reach
  rw [← same]
  refine ⟨fun h => timed avail display h,?_,?_,?_,display_live avail display full unique,?_,
    display_extra avail display full,?_,display_land avail display full⟩
  · intro k u m h
    obtain ⟨_,_,eq⟩ := (token_cells avail display lookup good k u h).mp m
    cases eq
    rfl
  · intro z a observed
    rw [lookup] at observed
    cases injective.mp (Option.some.inj observed)
    exact token_value avail display lookup good z
  · intro k u m h
    obtain ⟨_,_,_,eq⟩ := (location_cells avail display full k u h).mp m
    cases eq
    rfl
  · intro k u m h
    obtain ⟨_,_,_,eq⟩ := (extra_cells avail display full k u h).mp m
    cases eq
    rfl
  · intro k u m h
    obtain ⟨_,_,eq⟩ := (area_cells avail display full k u h).mp m
    cases eq
    rfl

end Joint.Plot
