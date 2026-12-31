import Protagonist.PlotPanelExtra
import Protagonist.ModulePlotTime

/-! 同名格按完整坐标读取。可见排序只会重排，变化则新值至少写一次，
    未变化时保留旧格，不从同类其他目标或封锁行借值。 -/
namespace Joint.Plot
open Rule Rule.Machine Rule.Space.Safety
open Joint.ModuleSupport.Delta
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def headed (xs : Grid) (tag : String) (n : Nat) :=
  ∀ (k v : Coord), (k,v) ∈ xs → k.head? = some tag → k.length = n

theorem canonical_head {key : Coord} {tag : String}
    (label : key.head? = some tag) (plain : tag ≠ "标志") (v : Coord) :
    canonRow (key ++ ["="] ++ v) = key ++ ["="] ++ v := by
  cases key with
  | nil => contradiction
  | cons a tail =>
    have name : a = tag := Option.some.inj label
    subst a
    simp only [List.cons_append]
    unfold canonRow
    split
    · rename_i eq
      exact False.elim (plain (List.cons.inj eq).1)
    · rfl

theorem same_row {xs ys : Grid} {ks : List Coord}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    {key : Coord} {tag : String} (label : key.head? = some tag)
    (plain : tag ≠ "标志") (sep : tag ≠ "=")
    (old : headed xs tag key.length) (new : headed ys tag key.length)
    {r : Coord} (member : r ∈ changedRows xs ys ks) (target : r.take key.length = key) :
    r = report ys key := by
  obtain ⟨k,inside,_,rfl⟩ := changed_iff.mp member
  have first : (canonRow (report ys k)).head? = some tag := by
    have h := congrArg List.head? target
    rw [← label,← h]
    cases key with
    | nil => contradiction
    | cons _ _ => cases (canonRow (report ys k)) <;> rfl
  rw [head_canon] at first
  have origin : k.head? = some tag := by
    cases k with
    | nil => exact False.elim (sep (Option.some.inj first).symm)
    | cons _ _ => exact first
  rw [report,canonical_head origin plain] at target ⊢
  have size : k.length = key.length := by
    obtain ⟨⟨a,b⟩,inList,rfl⟩ := List.mem_map.mp ((keys k).mp inside)
    exact (List.mem_append.mp inList).elim (fun m => old _ _ m origin) (fun m => new _ _ m origin)
  rw [List.append_assoc,← size,List.take_left] at target
  rw [target]
  rfl

theorem fold_slot {key goal : Coord} (P : Public → Prop)
    (apart : ∀ (s : Public) (r : Coord), r.take key.length ≠ key → P s → P (s.write r))
    (change : ∀ s : Public, P (s.write goal)) {rs : List Coord}
    (fixed : ∀ r ∈ rs, r.take key.length = key → r = goal)
    (s : Public) (carry : P s ∨ goal ∈ rs) : P (rs.foldl Public.write s) := by
  induction rs generalizing s with
  | nil => exact carry.resolve_right (by simp)
  | cons x xs ih =>
    apply ih (fun r m => fixed r (List.mem_cons_of_mem _ m))
    rcases carry with known|listed
    · left
      by_cases matchKey : x.take key.length = key
      · rw [fixed _ List.mem_cons_self matchKey];exact change _
      · exact apart s x matchKey known
    · rcases List.mem_cons.mp listed with rfl|tail
      · exact Or.inl (change _)
      · exact Or.inr tail

theorem write_slot {xs ys : Grid} {ks : List Coord}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    {key : Coord} {tag : String} (label : key.head? = some tag)
    (plain : tag ≠ "标志") (sep : tag ≠ "=")
    (old : headed xs tag key.length) (new : headed ys tag key.length)
    (P : Public → Prop)
    (apart : ∀ (s : Public) (r : Coord), r.take key.length ≠ key → P s → P (s.write r))
    (change : ∀ s : Public, P (s.write (report ys key)))
    (s : Public) (carry : value xs key = value ys key → P s) :
    P ((changedRows xs ys ks).foldl Public.write s) := by
  refine fold_slot (key:=key) P apart change
    (fun _ member => same_row keys label plain sep old new member) s ?_
  by_cases same : value xs key = value ys key
  · exact Or.inl (carry same)
  · right
    have r := changed_key keys same
    rw [report,canonical_head label plain] at r
    exact r

theorem filter_same {α : Type} (xs : List (String × α)) {a b : String}
    (ne : a ≠ b) : (xs.filter (·.1 != b)).lookup a = xs.lookup a := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨k,v⟩
    by_cases same : k = b
    · subst k
      simp [List.lookup_cons,show (a == b) = false by simp [ne],ih]
    · simp [List.lookup_cons,same,ih]

theorem amount_write (s : Public) (z k : String) :
    s.write ["实物",z,"密","=",k] =
        (if Make.boards.contains z then
          {s with amounts := (z,k.toNat?.getD 0)::(s.amounts.filter (·.1 != z))}
        else s) := rfl

theorem live_write (s : Public) (a : String) (vs : Coord) :
    (s.write ("角色"::a::"="::vs)).live =
      (let rest := s.live.filter (·.1 != a)
       match vs with
       | [z,"活"] => if z == "远方" || Make.boards.contains z then (a,z)::rest else rest
       | _ => rest) := rfl

theorem omitted_amount (z : String) (s : Public) (r : Coord)
    (diff : r.take 3 ≠ ["实物",z,"密"]) : (s.write r).amount z = s.amount z := by
  refine cases_public s r (fun row t =>
    row.take 3 ≠ ["实物",z,"密"] → t.amount z = s.amount z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ diff
  all_goals intros;intro away;first | rfl | skip
  rename_i x k
  have ne : z ≠ x := fun e => away (by rw [e];rfl)
  rw [amount_write]
  split
  · simp [Public.amount,List.lookup_cons,show (z == x) = false by simp [ne],filter_same _ ne]
  · rfl

theorem omitted_live (a : String) (s : Public) (r : Coord)
    (diff : r.take 2 ≠ ["角色",a]) : (s.write r).live.lookup a = s.live.lookup a := by
  refine cases_public s r (fun row t =>
    row.take 2 ≠ ["角色",a] → t.live.lookup a = s.live.lookup a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ diff
  all_goals intros;intro away;first | rfl | skip
  · rename_i x vs
    have ne : a ≠ x := fun e => away (by rw [e];rfl)
    rw [live_write]
    dsimp only
    split
    · split <;> simp [List.lookup_cons,show (a == x) = false by simp [ne],filter_same _ ne]
    · exact filter_same _ ne
  · rw [amount_write];split <;> rfl

theorem omitted_attached (a : String) (s : Public) (r : Coord)
    (diff : r.take 2 ≠ ["附着",a]) : a ∈ s.attached → a ∈ (s.write r).attached := by
  refine cases_public s r (fun row t =>
    row.take 2 ≠ ["附着",a] → a ∈ s.attached → a ∈ t.attached) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ diff
  all_goals intros;intro away present;first | exact present | skip
  · rename_i x k
    have ne : a ≠ x := fun e => away (by rw [e];rfl)
    change a ∈ (if k.toNat?.getD 0 > 0 then x::s.attached.erase x else s.attached.erase x)
    have retained : a ∈ s.attached.erase x := by simpa [List.mem_erase_of_ne ne] using present
    split
    · exact List.mem_cons_of_mem _ retained
    · exact retained
  · rw [amount_write];split <;> assumption

theorem omitted_land (s : Public) (r : Coord)
    (diff : r.take 1 ≠ ["领地"]) : (s.write r).territory = s.territory := by
  refine cases_public s r (fun row t =>
    row.take 1 ≠ ["领地"] → t.territory = s.territory) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ diff
  all_goals intros;intro away;first | rfl | skip
  · exact False.elim (away rfl)
  · rw [amount_write];split <;> rfl

end Joint.Plot
