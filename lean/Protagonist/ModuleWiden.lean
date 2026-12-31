import Protagonist.ModuleRounds
import Protagonist.CastWireSupport

/-! 将真实地址的全部语义槽同时装回。任意 Asked.more 子列只要求成员包含，
    允许重复和乱序。原姓名唯一性由正式 F1 校验给出。 -/
namespace Joint.ModuleSupport
open Rule CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {u : Assigned}
   {ds : Option Make.Calendar} {ex : Option Lean.Json}

def whole (g : Input) (d : Digits) := d.alt ++ named g.sorted d.sem

def exactScope (s : Seed) (g : Input) (d : Digits) :=
  fromAddress s g d (whole g d) (some d.ordered) (some d.ex)

theorem whole_asked (g : Input) (d : Digits) :
    Asked g d (whole g d) (some d.ordered) (some d.ex) := .more _ (List.Subset.refl _)

private theorem take_lookup {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {a : α} {x : β} (hit : xs.lookup a = some x) : (a,x) ∈ xs := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

private theorem sem_name {a : String} (mem : a ∈ (named g.sorted d.sem).map Prod.fst) :
    a ≠ "局外人" := by
  have seen := g.order.subset ((CastWire.basic_sub _ d.sem).subset mem)
  have card := (List.mem_filter.mp seen).2
  exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp card).1

theorem whole_nodup (dec : Decoded s g cap i d) (ok : Casting.Valid (CastWire.expected s g d)) :
    ((whole g d).map Prod.fst).Nodup := by
  have names := (CastWire.reordered dec).nodup (CastWire.distinct_names ok)
  have ordinary : g.cards.Nodup := List.Pairwise.filter _ names
  have core : ((named g.sorted d.sem).map Prod.fst).Nodup :=
    (CastWire.basic_sub _ _).nodup (g.order.symm.nodup ordinary)
  rw [whole,List.map_append]
  rcases CastWire.alt_shape dec with eq|⟨_,_,eq⟩
  · simpa [eq]
  rw [eq,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.nodup_cons]
  exact ⟨fun m => sem_name m rfl,core⟩

private theorem named_snd {xs : List String} {ys : List Slot} {a : String} {r : Slot}
    (mem : (a,r) ∈ xs.zip ys) : r ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons x xs ih =>
    cases ys with
    | nil => simp at mem
    | cons y ys =>
      rcases List.mem_cons.mp mem with eq|later
      · exact List.mem_cons.mpr (Or.inl (Prod.mk.inj eq).2)
      · exact List.mem_cons_of_mem _ (ih later)

def pool (g : Input) (a : String) :=
  if a == "局外人" then g.p.outsiders.map (fun k => Slot.mk k none [])
  else g.p.slots ++ [ModuleSupport.civilian]

theorem pooled (dec : Decoded s g cap i d) {a r} (mem : (a,r) ∈ whole g d) : r ∈ pool g a := by
  rcases List.mem_append.mp mem with alt|main
  · have out := dec.2.2.2.1
    unfold outside at out
    split at out
    · obtain ⟨k,available,eq⟩ := List.mem_map.mp (List.mem_of_getElem? out)
      rw [← eq] at alt
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp alt)
      exact List.mem_map.mpr ⟨k,available,rfl⟩
    · have eq := List.mem_singleton.mp (List.mem_of_getElem? out)
      simp [eq] at alt
  · have ne := sem_name (d := d) (g := g) (List.mem_map.mpr ⟨_,main,rfl⟩)
    have actual := ((g.exact_iff _).mp dec.1).1.subset (named_snd main)
    rw [pool,if_neg (by simp [ne])]
    rcases List.mem_append.mp actual with x|x
    · exact List.mem_append.mpr (Or.inl x)
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr (List.mem_replicate.mp x).2))

def choicesAt (p : Scope) (a : String) :=
  match p.assigned.lookup a with
  | some r => [r]
  | none =>
    if a == "局外人" then p.plan.outsiders.map (fun k => Slot.mk k none [])
    else p.plan.slots ++ [ModuleSupport.civilian]

private theorem equal_choices (dec : Decoded s g cap i d) (ok : Casting.Valid (CastWire.expected s g d))
    (sub : u ⊆ whole g d) (a : String) :
    let xs := choicesAt (exactScope s g d) a
    let ys := choicesAt (fromAddress s g d u ds ex) a
    xs ⊆ ys ∧ (ys ≠ [] → xs ≠ []) := by
  change (match (whole g d).lookup a with | some x => [x] | none => pool g a) ⊆
      (match u.lookup a with | some x => [x] | none => pool g a) ∧ _
  simp only [exactScope,fromAddress,choicesAt]
  cases hu : u.lookup a with
  | some r =>
    have got := SlotBridge.lookup_mem (whole_nodup dec ok) (sub (take_lookup hu))
    simp [got]
  | none =>
    cases hw : (whole g d).lookup a with
    | some r =>
      exact ⟨fun x hit => (List.mem_singleton.mp hit).symm ▸ pooled dec (take_lookup hw), by simp⟩
    | none => exact ⟨List.Subset.refl _,id⟩

theorem wider_at (dec : Decoded s g cap i d) (ok : Casting.Valid (CastWire.expected s g d))
    (ask : Asked g d u ds ex) :
    Wider (exactScope s g d) (fromAddress s g d u ds ex) := by
  have sub : u ⊆ whole g d := by
    cases ask with
    | blank => exact List.nil_subset _
    | outside | dated => exact List.subset_append_left ..
    | more _ mem => exact mem
  have compare := equal_choices (ds := ds) (ex := ex) dec ok sub
  refine ⟨rfl,rfl,rfl,rfl,?_,fun a => (compare ((exactScope s g d).origin a)).1,
    fun a => (compare ((exactScope s g d).origin a)).2⟩
  cases ask <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem occupied (dec : Decoded s g cap i d) {a : String}
    (member : a ∈ g.names ∨ a = "临时工？") : (exactScope s g d).options a ≠ [] := by
  let p := exactScope s g d
  change choicesAt p (p.origin a) ≠ []
  unfold choicesAt
  split
  · simp
  · split
    · rename_i _ out
      have found : "局外人" ∈ g.names := by
        have host : p.origin a = "局外人" := beq_iff_eq.mp out
        by_cases temp : a = "临时工？"
        · simp +decide [Scope.origin,temp] at host
        by_cases mimic : a = "模仿犯"
        · simp only [Scope.origin,beq_iff_eq,temp,mimic,↓reduceIte] at host
          have copy := (decoded_extras dec).1
          change p.copy ∈ Copies g at copy
          unfold Copies at copy
          split at copy
          · obtain ⟨x,mem,eq⟩ := List.mem_map.mp copy
            rw [← eq] at host
            have xe : x = "局外人" := host
            exact xe ▸ List.mem_of_mem_erase mem
          · rw [List.mem_singleton.mp copy] at host
            contradiction
        · simp only [Scope.origin,beq_iff_eq,temp,mimic,↓reduceIte] at host
          exact host ▸ member.resolve_right temp
      have out := dec.2.2.2.1
      simp only [outside,List.contains_iff_mem.mpr found,↓reduceIte] at out
      obtain ⟨k,mem,_⟩ := List.mem_map.mp (List.mem_of_getElem? out)
      exact List.ne_nil_of_mem (List.mem_map.mpr ⟨k,mem,rfl⟩)
    · simp

end Joint.ModuleSupport
