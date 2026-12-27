import Rules.DealSafetyStep
import Rules.Round

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

private theorem locate_member {lib : Library} {d : Formula}
    (distinct : (lib.map Formula.key).Nodup) (member : d ∈ lib) :
    ∃ tail, locate d.key lib = some (d,tail) := by
  induction lib with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨ne,ok⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with rfl|inTail
    · exact ⟨xs,by simp [locate]⟩
    · have diff : x.key ≠ d.key := fun eq => ne (List.mem_map.mpr ⟨d,inTail,eq.symm⟩)
      obtain ⟨tail,hit⟩ := ih ok inTail
      exact ⟨tail,by simp [locate,diff,hit]⟩

theorem registered {p : Program} {n : Node} {d : Formula}
    (checked : verify p = .ok ()) (node : n ∈ p.nodes) (row : d ∈ p.library) :
    Linked p.library d.key d.arg d.body := by
  obtain ⟨rest,hit⟩ := locate_member (distinct (verify_for checked node).1) row
  exact ⟨d,rest,hit,rfl,rfl⟩

theorem fixture (n : Node) (h : n ∈ Round.placement) : n ∈ Round.program.nodes := by
  apply List.mem_append_right
  unfold Round.body
  repeat' first | exact List.mem_append_right _ h | apply List.mem_append_left

private theorem base_library (d : Formula)
    (h : d ∈ placeRoots ∨ d ∈ giveRoots ∨ d ∈ restoreRoots) : d ∈ Round.program.library := by
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_left
  unfold roots
  simp only [List.mem_append]
  rcases h with a|a|a
  · exact .inl (.inl (.inr a))
  · exact .inl (.inr a)
  · exact .inr a

theorem installed {d : Formula} (verified : verify Round.program = .ok ())
    (h : d ∈ placeRoots ∨ d ∈ giveRoots ∨ d ∈ restoreRoots) :
    Linked Round.program.library d.key d.arg d.body := by
  have node := fixture (Round.placeAt "后手放置" "放置0" "3" (seat "J")) (List.mem_cons_self ..)
  exact registered verified node (base_library d h)

theorem actual_links (verified : verify Round.program = .ok ()) : PlaceLinks Round.program.library := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact installed (d := ⟨"G6.手牌","原主",seatT,.many .seq instanceT,
      hand (v "原主") (f "zones")⟩) verified (.inr (.inl (List.mem_iff_getElem?.mpr ⟨4,rfl⟩)))
  · exact installed (d := ⟨"G6.落点","原主",seatT,.many .seq placeT,
      targets (v "原主")⟩) verified (.inl (List.mem_iff_getElem?.mpr ⟨3,rfl⟩))
  · exact installed (d := ⟨"G6.张数","原主",seatT,.nat,
      sizeFor (v "原主")⟩) verified (.inl (List.mem_iff_getElem?.mpr ⟨4,rfl⟩))
  · exact installed (d := ⟨"G6.暗置","放置",playT,.many .seq entryT,
      placeZones⟩) verified (.inl (List.mem_iff_getElem?.mpr ⟨0,rfl⟩))

theorem zones_layout : ZoneLayout Round.program.schema := by
  exact ⟨_,rfl,rfl⟩

theorem zones_visible :
    grant Round.program.schema 20 .now "zones" = some (.many .seq entryT) := by decide +kernel

def stageKeys := ["后手放置","放置0","放置1","放置2","翻开","回收","复原"]

private theorem numbers : (stageKeys.all fun key =>
    (Round.program.nodes.filter (·.key == key)).length == 1) = true := by decide +kernel

theorem one_point {n : Node} (mem : n ∈ Round.program.nodes) (yes : n.guard = .b true)
    (selected : n.key ∈ stageKeys) (s : State) (env : Row) :
    guards Round.program s ⟨n.key,env⟩ = [n] := by
  have cardinal := beq_iff_eq.mp (List.all_eq_true.mp numbers _ selected)
  obtain ⟨only,eq⟩ := List.length_eq_one_iff.mp cardinal
  have e : n ∈ Round.program.nodes.filter (·.key == n.key) := List.mem_filter.mpr ⟨mem,by simp⟩
  rw [eq,List.mem_singleton] at e
  subst only
  simp only [guards,eq,List.filter_cons,yes,E.b,eval.eq_1,Pure.pure,Except.pure,
    Rule.Space.Safety.yes,if_true,List.filter_nil]

end Rule.Deal.Evidence
