import Protagonist.ModulePanelHead

/-! 单值公开格的增量读回。不依赖排序前后下标；所有变动于同一整批内处理。
    其他格只要求首坐标不同且不改变关心的投影。 -/
namespace Joint.ModuleSupport.Delta
open Rule Origin

def Single (xs : Grid) (k v : String) :=
  ([k],[v]) ∈ xs ∧ ∀ a b, (a,b) ∈ xs → a.head? = some k → a = [k] ∧ b = [v]

theorem Single.value {xs k v} (h : Single xs k v) : Delta.value xs [k] = [v] := by
  obtain ⟨mem,only⟩ := h
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
  have more : ∀ a b, (a,b) ∈ tail → a = [k] → b = [v] := by
    intro a b hit same
    refine (only a b ?_ ?_).2
    · rw [eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hit)
    · rw [same];rfl
  rw [Delta.value,eq,List.foldl_append,List.foldl_cons]
  simp only [take,↓reduceIte]
  clear only mem eq
  induction tail with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have prior := ih (fun a b m => more a b (List.mem_cons_of_mem _ m))
    have keep : take [k] [v] x = [v] := by
      rw [take]
      split
      · rename_i head
        exact more _ _ List.mem_cons_self head
      · rfl
    rwa [keep]

theorem head_canon (r : Coord) : (canonRow r).head? = r.head? := by
  unfold canonRow
  split <;> rfl

theorem standard {k : String} (other : k ≠ "标志") (v : String) :
    canonRow [k,"=",v] = [k,"=",v] := by
  unfold canonRow
  split
  · rename_i eq
    exact False.elim (other (List.cons.inj eq).1)
  · rfl

theorem single_changed {xs ys k old now ks}
    (keys : ∀ a, a ∈ ks ↔ a ∈ (xs ++ ys).map Prod.fst)
    (first : Single xs k old) (last : Single ys k now) (label : k ≠ "=") (plain : k ≠ "标志") :
    (∀ r ∈ changedRows xs ys ks, r.head? = some k → r = [k,"=",now]) ∧
    (old ≠ now → [k,"=",now] ∈ changedRows xs ys ks) := by
  constructor
  · intro row mem head
    obtain ⟨a,within,_,rfl⟩ := changed_iff.mp mem
    rw [head_canon] at head
    have target : a.head? = some k := by
      cases a with
      | nil =>
        have eq : "=" = k := Option.some.inj head
        exact False.elim (label eq.symm)
      | cons _ _ => exact head
    obtain ⟨⟨u,v⟩,loc,rfl⟩ := List.mem_map.mp ((keys a).mp within)
    have eq : u = [k] := (List.mem_append.mp loc).elim
      (fun m => (first.2 _ _ m target).1) (fun m => (last.2 _ _ m target).1)
    subst u
    simp only [report,last.value]
    exact standard plain _
  · intro diff
    apply changed_iff.mpr
    refine ⟨[k],(keys _).mpr (List.mem_map.mpr ⟨_,List.mem_append_left _ first.1,rfl⟩),?_,?_⟩
    · rw [first.value,last.value]
      exact fun eq => diff (List.cons.inj eq).1
    · simp only [report,last.value]
      exact (standard plain _).symm

theorem fold_single {α β : Type} {k t : String} {rs : List Coord}
    (write : α → Coord → α) (get : α → β) (now : β)
    (rest : ∀ p r, r.head? ≠ some k → get (write p r) = get p)
    (step : ∀ p, get (write p [k,"=",t]) = now)
    (all : ∀ r ∈ rs, r.head? = some k → r = [k,"=",t])
    (p : α) (need : get p ≠ now → [k,"=",t] ∈ rs) :
    get (rs.foldl write p) = now := by
  induction rs generalizing p with
  | nil =>
    exact Classical.byContradiction (fun ne => List.not_mem_nil (need ne))
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih (fun a m => all a (List.mem_cons_of_mem _ m))
    intro h
    by_cases head : r.head? = some k
    · rw [all _ List.mem_cons_self head,step] at h
      contradiction
    · rw [rest _ _ head] at h
      exact (List.mem_cons.mp (need h)).resolve_left (fun eq => head (eq ▸ rfl))

theorem single_sync {α β : Type} {xs ys k old now ks}
    (keys : ∀ a, a ∈ ks ↔ a ∈ (xs ++ ys).map Prod.fst)
    (first : Single xs k old) (last : Single ys k now) (label : k ≠ "=") (plain : k ≠ "标志")
    (write : α → Coord → α) (get : α → β) (read : String → β)
    (rest : ∀ p r, r.head? ≠ some k → get (write p r) = get p)
    (step : ∀ p, get (write p [k,"=",now]) = read now)
    (p : α) (held : get p = read old) :
    get ((changedRows xs ys ks).foldl write p) = read now := by
  obtain ⟨unique,needed⟩ := single_changed keys first last label plain
  exact fold_single write get _ rest step unique _ (fun ne => needed (fun eq => ne
    (held.trans (congrArg read eq))))

end Joint.ModuleSupport.Delta
