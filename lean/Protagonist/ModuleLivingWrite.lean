import Protagonist.ModuleLivingKeys
import Protagonist.ModuleSupplyWrite

/-! 角色键只写一个地区和一个死活值。删去死者时 erase 只移除
    首次出现，所以必须在同批每笔写入前后都保持无重复。 -/
namespace Joint.ModuleSupport.Delta
open Rule Joint.Plot
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

def Distinct (s : Panel) := (s.places.map Prod.fst).Nodup ∧ s.dead.Nodup

def Entry (v : Coord) (a : String) (s : Panel) :=
  (∀ z, s.places.lookup a = some z ↔ ∃ flag, v = [z,flag]) ∧
  (a ∈ s.dead ↔ ∃ z, v = [z,"死"])

def cleared (s : Panel) (a : String) :=
  {s with places := s.places.filter (·.1 != a), dead := s.dead.erase a}

theorem role_write (s : Panel) (a : String) (xs : Coord) :
    s.write ("角色"::a::"="::xs) =
      (let t := cleared s a
       match xs with
       | [z,status] => {t with places := (a,z)::t.places, dead := if status == "死" then a::t.dead else t.dead}
       | _ => t) := by
  cases xs with
  | nil => rfl
  | cons z xs =>
    cases xs with
    | nil => rfl
    | cons f xs => cases xs <;> rfl

theorem cleared_away (s : Panel) (a : String) :
    a ∉ (cleared s a).places.map Prod.fst := by
  intro mem
  obtain ⟨x,m,eq⟩ := List.mem_map.mp mem
  exact bne_iff_ne.mp (List.mem_filter.mp m).2 eq

theorem Distinct.clear {s : Panel} (ok : Distinct s) (a : String) :
    Distinct (cleared s a) :=
  ⟨(List.filter_sublist.map _).nodup ok.1, List.Nodup.erase _ ok.2⟩

theorem Distinct.write {s : Panel} (ok : Distinct s) (r : Coord) : Distinct (s.write r) := by
  refine cases_panel s r (fun _ t => Distinct t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros;first | exact ok | skip
  rename_i a xs
  rw [role_write]
  dsimp only
  split
  · have fresh := ok.clear a
    refine ⟨List.nodup_cons.mpr ⟨cleared_away _ _,fresh.1⟩,?_⟩
    dsimp only
    split
    · exact List.nodup_cons.mpr ⟨ok.2.not_mem_erase,fresh.2⟩
    · exact fresh.2
  · exact ok.clear _

theorem Distinct.apply {s : Panel} (ok : Distinct s) (rows : List Coord) :
    Distinct (rows.foldl Panel.write s) := by
  induction rows generalizing s with
  | nil => exact ok
  | cons r rs ih => exact ih (ok.write _)

theorem Entry.other {a v s} (known : Entry v a s) (r : Coord)
    (diff : r.take 2 ≠ ["角色",a]) : Entry v a (s.write r) := by
  refine cases_panel s r (fun row t => row.take 2 ≠ ["角色",a] → Entry v a t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ diff
  all_goals intros; intro;first | exact known | skip
  rename_i x xs apart
  have ne : a ≠ x := fun e => apart (by rw [e];rfl)
  rw [role_write]
  dsimp only
  split
  · simp only [Entry,cleared,List.lookup_cons,show (a == x) = false by simp [ne],
      filter_same _ ne]
    split <;> simpa [ne,List.mem_erase_of_ne ne] using known
  · simpa only [Entry,cleared,filter_same _ ne,List.mem_erase_of_ne ne] using known

theorem Entry.changed {s : Panel} (ok : Distinct s) (a : String) (v : Coord) :
    Entry v a (s.write ("角色"::a::"="::v)) := by
  have absent : (cleared s a).places.lookup a = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p h
    exact bne_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (List.mem_filter.mp h).2))
  have clean : a ∉ (cleared s a).dead := ok.2.not_mem_erase
  rw [role_write]
  dsimp only
  split
  · simp only [Entry,List.lookup_cons_self]
    split <;> simp_all
  · rename_i no
    simp only [Entry,absent,clean]
    constructor
    · intro z
      exact ⟨by intro h;contradiction,fun ⟨f,h⟩ => False.elim (no z f h)⟩
    · exact ⟨False.elim,fun ⟨z,h⟩ => no z "死" h⟩

theorem apply_entry {rs : List Coord} {s : Panel} {v a}
    (fixed : ∀ r ∈ rs, r.take 2 = ["角色",a] → r = "角色"::a::"="::v)
    (ok : Distinct s) (carry : Entry v a s ∨ "角色"::a::"="::v ∈ rs) :
    Entry v a (rs.foldl Panel.write s) := by
  induction rs generalizing s with
  | nil => exact carry.resolve_right (by simp)
  | cons x xs ih =>
    apply ih (fun r m => fixed r (List.mem_cons_of_mem _ m)) (ok.write x)
    rcases carry with known|listed
    · left
      by_cases matchKey : x.take 2 = ["角色",a]
      · rw [fixed _ List.mem_cons_self matchKey];exact Entry.changed ok _ _
      · exact known.other _ matchKey
    · rcases List.mem_cons.mp listed with rfl|tail
      · exact Or.inl (Entry.changed ok _ _)
      · exact Or.inr tail

theorem write_entry {xs ys : Grid} {ks : List Coord} {s : Panel} {a}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (old : headed xs "角色" 2) (new : headed ys "角色" 2)
    (ok : Distinct s) (carry : Entry (value xs ["角色",a]) a s) :
    Entry (value ys ["角色",a]) a ((changedRows xs ys ks).foldl Panel.write s) := by
  have label : ["角色",a].head? = some "角色" := rfl
  have plain : "角色" ≠ "标志" := by decide
  refine apply_entry (fun _ m => same_row keys label plain (by decide) old new m) ok ?_
  by_cases same : value xs ["角色",a] = value ys ["角色",a]
  · exact Or.inl (same ▸ carry)
  · have r := changed_key keys same
    rw [report,canonical_head label plain] at r
    exact Or.inr r

end Joint.ModuleSupport.Delta
