import Protagonist.ModuleOriginsCheck
import Protagonist.ModuleFaceRead

/-! 完整制作从原日历取得唯一当事项。模仿犯经复制分派的槽和临时工的
    两个名称均按原制作取单值。群体事件单独判定，不为版图查找身份。 -/
namespace Joint.ModuleSupport.Origins
open Rule SlotRelation CastStage

variable {s : Seed} {g : Input} {d : Digits} {p : Scope} {e : Section} {t : Item}
    {a key actor note : String} {σ : Value}

theorem slot_one (cast : Real.Cast s g d) (mem : Real.host a ∈ g.names) :
    (exactScope s g d).options a = [Real.slot g d a] := by
  obtain ⟨x,eq⟩ := cast.assigned mem
  change (match (whole g d).lookup (Real.originalName d (Real.host a)) with
    | some x => [x] | none => pool g (Real.originalName d (Real.host a))) = _
  rw [Real.slot,Real.base,eq]; rfl

def Named (p : Scope) (t : Item) := t.crowd = false → ∀ a ∈ t.names, ∃ x, p.options a = [x]

theorem day_row (cast : Real.Cast s g d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    items (exactScope s g d) e.date e.code = [⟨key,actor⟩] ∧
      Named (exactScope s g d) ⟨key,actor⟩ := by
  have row : items (exactScope s g d) e.date e.code = [⟨key,actor⟩] := by
    simp [items,exactScope,fromAddress,line]
  refine ⟨row,?_⟩
  intro one a named
  obtain ⟨_,_,dec⟩ := cast.pos
  obtain ⟨today⟩ := on_date dec .blank (fun _ => "") (show Scheduled d e.date e.code from
    ⟨_,_,_,line⟩)
  have atDay := today.before
  rw [row,readItem,exact_day,decimal_index] at atDay
  have id : Item.mk key actor = today.t := Option.some.inj atDay
  have wide := today.after
  rw [← id,readItem] at wide
  simp only [Bind.bind,Option.bind_eq_some] at wide
  obtain ⟨_,_,pos⟩ := wide
  have valid : Item.mk key actor ∈ (Make.events s.m e.code).flatMap (fun k =>
      (if (Item.mk k "").crowd then Make.boards else g.names).map (Item.mk k)) :=
    List.mem_of_getElem? pos
  obtain ⟨k,_,atEntry⟩ := List.mem_flatMap.mp valid
  obtain ⟨name,scope,eq⟩ := List.mem_map.mp atEntry
  injection eq with k_eq n_eq
  subst key actor
  have group : (Item.mk k "").crowd = false := one
  simp only [group,Bool.false_eq_true,↓reduceIte] at scope
  refine ⟨_,slot_one cast ?_⟩
  unfold Item.names at named
  dsimp only at named
  split at named
  · rename_i temp
    rw [beq_iff_eq.mp temp] at scope
    simp at named
    rcases named with rfl|rfl <;> exact scope
  · have eq := List.mem_singleton.mp named
    subst a
    simpa [Real.host,show name ≠ "临时工？" from fun h => cast.hidden (h ▸ scope)] using scope

theorem read_head (p : Scope) (a : String) (σ : Value) :
    p.read a (exactValue σ (p.axis a).1) = (p.options a).head? := by
  rw [Scope.read,exact_face,decimal_index,List.head?_eq_getElem?];rfl

theorem read_only (σ : Value) (e : Section) (t : Item) :
    readItem [t] (exactValue σ (dayAxis e.date [t]).1) = some t := by
  rw [dayAxis,readItem]
  dsimp only
  rw [exact_day,decimal_index];rfl

theorem day_zero (σ : Value) (e : Section) (t : Item) :
    exactValue σ (dayAxis e.date [t]).1 ∈ (dayAxis e.date [t]).2 :=
  number_index (i := 0) (n := 1) (by decide)

theorem face_in {a : String} (σ : Value) (h : p.options a ≠ []) :
    exactValue σ (p.axis a).1 ∈ (p.axis a).2 :=
  number_index (i := 0) (List.ne_nil_iff_length_pos.mp h)

private theorem all_known (yes : opening p e t = true) (each : Named p t)
    (member : a ∈ t.names) (one : t.crowd = false)
    (ordinary : (e.announced && t.names.length > 1) = false) :
    ∀ x ∈ p.options a, p.pass e.start.prior t a (p.current e.start.prior a x)
        (!e.announced) = e.announced := by
  obtain ⟨x,eq⟩ := each one a member
  intro v hit
  rw [eq] at hit
  have face := List.mem_singleton.mp hit
  subst v
  have limit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp yes).1).1).1
  simp only [entryOK,one,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at limit
  cases announced : e.announced with
  | false =>
    rw [announced] at limit
    have no := List.any_eq_false.mp limit a member
    simpa [eq] using no
  | true =>
    have own : t.names = [a] := by
      unfold Item.names at member ordinary ⊢
      split at member
      · rename_i two
        simp [two,announced] at ordinary
      · rename_i single
        simp [single,List.mem_singleton.mp member]
    rw [announced,own] at limit
    simpa [eq] using limit

theorem actor_check (p : Scope) (e : Section) (t : Item) (each : Named p t) :
    Check σ (actorRows p e [t]) (opening p e t = true) := by
  apply Check.of_iff
  intro ρ
  simp only [actorRows,holds_cons,allows_unary,holds_map,day_zero,read_only,Option.any,true_and]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro a active
  obtain ⟨_,bad⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp active).2
  obtain ⟨x,slot,wrong⟩ := List.any_eq_true.mp bad
  simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true,List.contains_iff_mem,
    bne_iff_ne] at wrong
  apply (pair_allows _ _ _ _ _).mpr
  refine ⟨day_zero ρ e t,face_in ρ (List.ne_nil_of_mem slot),?_⟩
  rw [read_only]
  by_cases exempt : (t.crowd || !t.names.contains a || (e.announced && t.names.length > 1)) = true
  · simp only [Option.any,exempt,Bool.true_or]
  have no : t.crowd = false ∧ (e.announced && t.names.length > 1) = false :=
    ⟨(Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr exempt)).1).1,
      (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr exempt)).2⟩
  exact False.elim (wrong.2 (all_known h each wrong.1 no.1 no.2 x slot))

end Joint.ModuleSupport.Origins
