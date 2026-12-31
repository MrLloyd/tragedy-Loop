import Protagonist.ModuleSupplyWrite
import Protagonist.PlotPublic

/-! 从真实公开表单向读值。槽位允许“零”与“无槽”的不同传输，公开数字均读为零。
    同一位置的附着按原盘重数统计，只忽略库存。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Casting Rule.Deal Rule.Deal.Evidence
  Rule.Ledger Joint.Plot
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

def gauge (r : Row) :=
  match r.lookup "meter" with
  | some (.just (.n n)) => n
  | _ => 0

def hosts (r : Row) (a : String) :=
  if a = "库存" then 0 else (Invariant.items r "attached").count (V.key "位置" a)

theorem meter_part (w : Rule.View) : partFor w "槽" ((panelParts w)[5]'(by exact (by decide : 5 < 13))) :=
  part_index (i:=5) w (by decide) (by decide +kernel)

theorem meter_cells {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Rule.Space.Safety.Covers Round.program.schema (side snap w)) :
    ∀ (k u : Coord), k.head? = some "槽" →
      ((k,u) ∈ xs ↔ ∃ n, (side snap w).lookup "meter" = some (.just (.n n)) ∧
        (k,u) = (["槽"],[toString n])) := by
  obtain ⟨lib,out,evalPart,data⟩ := at_part display (meter_part w)
  change eval lib (Rule.Source.view snap) Origin.unitEnv
    (History.whenSome "槽" (.field w "meter") (E.n 0)) = .ok out at evalPart
  obtain ⟨_,rd,typed⟩ := full "meter" _ rfl
  have look := panel_field avail
    (show grant Round.program.schema 310 w "meter" = some (.opt .nat) by
      cases w <;> first | contradiction | decide +kernel) rd lib
  intro k u header
  rw [data _ _ header,rd]
  rcases typed_opt typed with rfl|⟨_,rfl,t⟩
  · rw [History.whenSome,eval.eq_6,present,eval.eq_4,look] at evalPart
    have r : eval lib (Rule.Source.view snap) Origin.unitEnv
        (.empty .seq History.rowT) = .ok out := evalPart
    rw [E.empty,eval.eq_1] at r
    cases r
    constructor
    · rintro ⟨_,_,_,eq,mem⟩
      cases eq;contradiction
    · rintro ⟨_,eq,_⟩
      cases eq
  · obtain ⟨n,rfl⟩ := typed_nat t
    rw [History.whenSome,eval.eq_6,present,eval.eq_4,look] at evalPart
    have r : eval lib (Rule.Source.view snap) Origin.unitEnv
        (History.cell [txt "槽"] [text (Casting.get (.field w "meter") (E.n 0))]) =
      .ok out := evalPart
    have h : eval lib (Rule.Source.view snap) Origin.unitEnv
        (text (Casting.get (.field w "meter") (E.n 0))) =
          .ok (.key "文本" (toString n)) := by
      rw [text,eval.eq_4,Casting.get,eval.eq_5,look,E.n,eval.eq_1]
      rfl
    rw [text_cell _ h] at r
    cases r
    simp [cell_one]

theorem meter_value {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Rule.Space.Safety.Covers Round.program.schema (side snap w)) :
    ∃ x, value xs ["槽"] = [x] ∧ x.toNat?.getD 0 = gauge (side snap w) := by
  have read := meter_cells avail display full ["槽"]
  rcases value_mem xs ["槽"] ["撤下"] with empty|found
  · refine ⟨_,empty,?_⟩
    rw [absent_nat,Option.getD_none,gauge]
    split
    · rename_i n rd
      have same := value_of ((read _ rfl).mpr ⟨n,rd,rfl⟩) (by
        intro u m
        obtain ⟨i,other,e⟩ := (read _ rfl).mp m
        rw [rd] at other;cases other;exact (Prod.mk.inj e).2)
      exact False.elim (num_ok (same.symm.trans empty))
    · rfl
  obtain ⟨n,rd,e⟩ := (read _ rfl).mp found
  exact ⟨_,(Prod.mk.inj e).2,by rw [decimal_index,gauge,rd];rfl⟩

theorem extra_value {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Rule.Space.Safety.Covers Round.program.schema (side snap w)) (a : String) :
    value xs ["附着",a] = quoted (hosts (side snap w) a) := by
  have read := extra_cells avail display full ["附着",a]
  rcases value_mem xs ["附着",a] ["撤下"] with empty|found
  · rw [value,empty,quoted,hosts]
    have no : a ≠ "库存" → V.key "位置" a ∉ Invariant.items (side snap w) "attached" := by
      intro diff mem
      have same := value_of ((read _ rfl).mpr ⟨a,mem,diff,rfl⟩) (by
        intro u m
        obtain ⟨i,_,_,e⟩ := (read _ rfl).mp m
        simp only [extraRow,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at e
        exact e.1.symm ▸ e.2)
      exact num_ok (same.symm.trans empty)
    by_cases eq : a = "库存"
    · simp [eq]
    · simp [eq,List.count_eq_zero_of_not_mem (no eq)]
  obtain ⟨i,mem,diff,e⟩ := (read _ rfl).mp found
  have same : a = i := (List.cons.inj (List.cons.inj (Prod.mk.inj e).1).2).1
  subst i
  rw [quoted,hosts,if_neg diff,if_neg (Nat.ne_of_gt (List.count_pos_iff.mpr mem))]
  exact (Prod.mk.inj e).2


theorem stock_value {snap w xs vals} (sideOk : w ≠ Rule.View.past)
    (display : Display snap w xs) (actual : (side snap w).lookup "tokens" = some (cells vals))
    (good : Good (Invariant.entityPlaces (side snap w)) vals) (z kind : String) :
    value xs ["实物",z,kind] = quoted (Ledger.measure (z,kind) vals) := by
  have read := token_cells sideOk display actual good ["实物",z,kind]
  have account (u) (m : (["实物",z,kind],u) ∈ xs) : u = quoted (Ledger.measure (z,kind) vals) := by
    obtain ⟨⟨⟨a,k⟩,n⟩,mem,hit⟩ := (read u rfl).mp m
    simp only [tokenCoord,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at hit
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hit
    rw [single_amount good.single mem,quoted,if_neg (Nat.ne_of_gt (good.domain _ mem).2.1)]
  by_cases seen : (z,kind) ∈ vals.map Prod.fst
  · obtain ⟨⟨_,n⟩,mem,eq⟩ := List.mem_map.mp seen
    cases eq
    exact value_of ((account _ ((read [toString n] rfl).mpr ⟨_,mem,rfl⟩)) ▸
      (read [toString n] rfl).mpr ⟨_,mem,rfl⟩) account
  rcases value_mem xs ["实物",z,kind] ["撤下"] with empty|found
  · rw [value,empty,absent seen,quoted,if_pos rfl]
  exact account _ found


structure Stored (r : Row) (xs : Grid) : Prop where
  token : headed xs "实物" 3
  item : headed xs "附着" 2
  slot : headed xs "槽" 1
  counter : ∀ a k vals, r.lookup "tokens" = some (cells vals) →
    value xs ["实物",a,k] = quoted (Ledger.measure (a,k) vals)
  attached : ∀ a, value xs ["附着",a] = quoted (hosts r a)
  meter : ∃ v, value xs ["槽"] = [v] ∧ v.toNat?.getD 0 = gauge r

theorem stored_display {j first s snap w xs}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s)
    (avail : w ≠ Rule.View.past) (display : Display snap w xs)
    (same : side snap w = s.now) : Stored s.now xs := by
  have valid := grid_actual init reach avail display same
  refine ⟨valid.token,valid.item,?_,?_,?_,?_⟩
  all_goals
    have full : Rule.Space.Safety.Covers Round.program.schema (side snap w) :=
      same.symm ▸ (Invariant.reachable_layout init reach).1.1
  · intro k u m h
    obtain ⟨_,_,eq⟩ := (meter_cells avail display full k u h).mp m
    cases eq
    rfl
  · obtain ⟨vals,read,good⟩ : Rule.Ledger.Ready (side snap w) := same.symm ▸ reachable_stock init reach
    rw [← same]
    intro a k xs actual
    rw [read] at actual
    cases injective.mp (Option.some.inj actual)
    exact stock_value avail display read good _ _
  · rw [← same]
    exact extra_value avail display full
  · rw [← same]
    exact meter_value avail display full

end Joint.ModuleSupport.Delta
