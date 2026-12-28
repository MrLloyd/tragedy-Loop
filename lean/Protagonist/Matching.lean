import Protagonist.Family

/-! 槽容量以等值元素的重数表示。内部副本号只用于增广。
    每一次真正删边都要独立验算失败割，搜索本身不作为否定依据。 -/
namespace Joint.Matching

variable {α : Type} [DecidableEq α]

abbrev Graph (α : Type) := List (List α)
abbrev Occupied := List (Nat × Nat)

def Fits : Graph α → List α → Prop
  | [], [] => True
  | row :: rows, x :: xs => x ∈ row ∧ Fits rows xs
  | _, _ => False

def Valid (rows : Graph α) (stock xs : List α) : Prop := xs.Perm stock ∧ Fits rows xs

def trapped (stock cut row : List α) : Bool :=
  stock.all fun x => decide (x ∉ row ∨ x ∈ cut)

def strictCut (rows : Graph α) (stock cut : List α) : Bool :=
  decide ((stock.filter (· ∈ cut)).length < (rows.filter (trapped stock cut)).length)

private theorem bounded {rows : Graph α} {stock xs : List α} (cut : List α)
    (h : Fits rows xs) (sub : xs ⊆ stock) :
    (rows.filter (trapped stock cut)).length ≤ (xs.filter (· ∈ cut)).length := by
  induction rows generalizing xs with
  | nil => simp
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change x ∈ row ∧ Fits rows xs at h
      have h' := ih h.2 ((List.cons_subset.mp sub).2)
      by_cases e : trapped stock cut row = true
      · have hx := (List.all_eq_true.mp e) x (List.cons_subset.mp sub).1
        have hm := (of_decide_eq_true hx).resolve_left (fun f => f h.1)
        simpa [e,hm] using h'
      · by_cases hm : x ∈ cut
        · simpa [e,hm] using (Nat.le_succ_of_le h')
        · simpa [e,hm] using h'

/-- 无论增广搜索提供什么割，受支持的赋值不能被它排除。 -/
theorem survives {rows : Graph α} {stock xs : List α} (cut : List α)
    (h : Valid rows stock xs) : strictCut rows stock cut = false := by
  have b := bounded cut h.2 h.1.subset
  rw [(h.1.filter (· ∈ cut)).length_eq] at b
  simp [strictCut,Nat.not_lt.mpr b]

/-- 位号为库存位置。重复身份各占一位，库存缩短时重新编号。 -/
def mask : List Nat → Nat
  | [] => 0
  | s::xs => 2^s ||| mask xs

theorem mask_iff (xs : List Nat) (k : Nat) : (mask xs).testBit k = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons s xs ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons,eq_comm (a := s)]

def remaining (indices : List Nat) (bits : Nat) (seen : List Nat) : List Nat :=
  indices.filter fun s => bits.testBit s && !seen.contains s

theorem remaining_iff (n : Nat) (xs seen : List Nat) (k : Nat) :
    k ∈ remaining (List.range n) (mask xs) seen ↔ k < n ∧ k ∈ xs ∧ k ∉ seen := by
  simp [remaining,mask_iff]

/-- 仅展开当前行尚未访问的副本。反向边是该副本的旧持有人。 -/
def augment (indices edges : List Nat) (m : Occupied) :
    Nat → Nat → List Nat → Option Occupied × List Nat
  | 0, _, seen => (none,seen)
  | fuel+1, i, seen =>
    let avail := remaining indices (edges[i]?.getD 0) seen
    match avail.find? (fun s => (m.lookup s).isNone) with
    | some s => (some ((s,i)::m),s::seen)
    | none => match avail with
      | [] => (none,seen)
      | s::_ => match m.lookup s with
        | none => (some ((s,i)::m),s::seen)
        | some j =>
          let (answer,seen') := augment indices edges m fuel j (s::seen)
          match answer with
          | some m' => (some ((s,i)::m'.filter (·.1 != s)),seen')
          | none => augment indices edges m fuel i seen'

inductive Check (α : Type) where
  | full (occupied : Occupied)
  | cut (values : List α)
  deriving Repr, DecidableEq

/-- 对同一库存删除匹配边，保留其余占用并依次补空行。 -/
def repair (rows : Graph α) (stock : List α) (previous : Occupied := []) : Check α := Id.run do
  let slots := stock.zipIdx
  let indices := List.range stock.length
  let edges := rows.map fun row => mask <| slots.filterMap fun (s,k) =>
    if s ∈ row then some k else none
  let mut m := previous.filter fun (s,i) => (edges[i]?.getD 0).testBit s
  for i in List.range rows.length do
    if !m.any (·.2 == i) then
      let (candidate,seen) := augment indices edges m (stock.length+1) i []
      match candidate with
      | none => return .cut (seen.filterMap (stock[·]?))
      | some fresh => m := fresh
  return .full m

def rejects (rows : Graph α) (stock : List α) (previous : Occupied := []) : Bool :=
  match repair rows stock previous with
  | .full _ => false
  | .cut values => strictCut rows stock values

theorem keeps {rows : Graph α} {stock xs : List α} (previous : Occupied)
    (h : Valid rows stock xs) : rejects rows stock previous = false := by
  unfold rejects
  split
  · rfl
  · exact survives _ h

def supported (row : List α) (rest : Graph α) (stock : List α) (shrink : Bool) : List α :=
  let choices := Rule.Space.uniq (stock.filter (· ∈ row))
  if shrink then
    let old := match repair (row::rest) stock with
      | .full m => m
      | .cut _ => []
    choices.filter fun a => !rejects ([a]::rest) stock old
  else choices

theorem head_support {row : List α} {rest : Graph α} {stock xs : List α} {x : α}
    (shrink : Bool) : Valid (row::rest) stock (x::xs) ↔
      x ∈ supported row rest stock shrink ∧ Valid rest (stock.erase x) xs := by
  have hm : Valid (row::rest) stock (x::xs) ↔
      (x ∈ stock ∧ xs.Perm (stock.erase x)) ∧ (x ∈ row ∧ Fits rest xs) := by
    simp only [Valid,List.cons_perm_iff_perm_erase,Fits]
  rw [hm]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    have h : Valid ([x]::rest) stock (x::xs) :=
      ⟨List.cons_perm_iff_perm_erase.mpr ⟨h₁,h₂⟩,by simp [Fits,h₄]⟩
    refine ⟨?_,h₂,h₄⟩
    have hk := fun m => keeps m h
    cases shrink <;> simp [supported,h₁,h₃,hk]
  · rintro ⟨ha,h₂,h₄⟩
    have hp : x ∈ stock ∧ x ∈ row := by
      cases shrink <;> simp [supported] at ha
      · exact ha
      · exact ha.1
    exact ⟨⟨hp.1,h₂⟩,hp.2,h₄⟩

open Rule.Space

private def atIndex (shrink : Bool) : Graph α → List α → Nat → Option (List α)
  | [], stock, i => if stock.isEmpty && i == 0 then some [] else none
  | row::rest, stock, i => do
    let opts := supported row rest stock shrink
    let x ← opts[i % opts.length]?
    let xs ← atIndex shrink rest (stock.erase x) (i / opts.length)
    return x::xs

private theorem supported_le (row : List α) (rest : Graph α) (stock : List α) (shrink : Bool) :
    (supported row rest stock shrink).length ≤ stock.length := by
  have uniqueLe (xs : List α) : (uniq xs).length ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons _ _ ih => exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ih)
  have hl := Nat.le_trans (uniqueLe (stock.filter (· ∈ row))) (List.length_filter_le _ _)
  cases shrink with
  | false => exact hl
  | true => exact Nat.le_trans (List.length_filter_le _ _) hl

private theorem atIndex_exact (shrink : Bool) (rows : Graph α) (stock xs : List α) :
    Valid rows stock xs ↔
      ∃ i, i < falling stock.length rows.length ∧ atIndex shrink rows stock i = some xs := by
  induction rows generalizing stock xs with
  | nil =>
    cases stock <;> cases xs <;> simp [Valid,Fits,atIndex,falling]
  | cons row rest ih =>
    constructor
    · intro h
      cases xs with
      | nil => exact False.elim h.2
      | cons x xs =>
        obtain ⟨ho,hv⟩ := (head_support shrink).mp h
        have hx := (List.cons_perm_iff_perm_erase.mp h.1).1
        obtain ⟨i,hi,ei⟩ := ((Family.ofList _).exact x).mp ho
        obtain ⟨j,hj,ej⟩ := (ih _ _).mp hv
        rw [List.length_erase_of_mem hx] at hj
        obtain ⟨k,hk,hm,hd⟩ := Family.encode hi hj
        refine ⟨k,?_,?_⟩
        · rw [List.length_cons,falling]
          exact Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_right _ (supported_le _ _ _ _))
        · simp only [Family.ofList] at hm hd ei
          simp [atIndex,hm,hd,ei,ej]
    · rintro ⟨i,_,h⟩
      simp only [atIndex,Bind.bind,Option.bind_eq_some] at h
      obtain ⟨x,hx,ys,hy,e⟩ := h
      change some (x::ys) = some xs at e
      cases e
      have ho := List.mem_iff_getElem?.mpr ⟨_,hx⟩
      apply (head_support shrink).mpr
      refine ⟨ho,?_⟩
      exact atIndex_sound shrink rest _ _ _ hy
where
  atIndex_sound (b : Bool) (rs : Graph α) (st ws : List α) (k : Nat)
      (h : atIndex b rs st k = some ws) : Valid rs st ws := by
    induction rs generalizing st ws k with
    | nil =>
      simp [atIndex] at h
      rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
      exact ⟨.nil,True.intro⟩
    | cons row tail ih =>
      simp only [atIndex,Bind.bind,Option.bind_eq_some] at h
      obtain ⟨x,hx,ys,hy,e⟩ := h
      change some (x::ys) = some ws at e
      cases e
      exact (head_support b).mpr ⟨List.mem_iff_getElem?.mpr ⟨_,hx⟩,ih _ _ _ hy⟩

def assignments (rows : Graph α) (stock : List α) (shrink := true) : Family (List α) :=
  if hrej : shrink && rejects rows stock then
    { size := 0, get := fun _ => none, describes := Valid rows stock
      «exact» := by
        intro a
        simp
        intro h
        have := keeps [] h
        simp [this] at hrej }
  else
    { size := falling stock.length rows.length, get := atIndex shrink rows stock,
      describes := Valid rows stock, «exact» := atIndex_exact shrink rows stock }

@[simp] theorem describes_assignments (rows : Graph α) (stock xs : List α) (shrink : Bool) :
    (assignments rows stock shrink).describes xs ↔ Valid rows stock xs := by
  unfold assignments
  split <;> exact Iff.rfl

theorem assignment_iff (rows : Graph α) (stock xs : List α) (shrink : Bool) :
    (∃ i, i < (assignments rows stock shrink).size ∧
        (assignments rows stock shrink).get i = some xs) ↔ Valid rows stock xs :=
  ((assignments rows stock shrink).exact xs).symm.trans (describes_assignments rows stock xs shrink)

omit [DecidableEq α] in
theorem unrestricted (n : Nat) (stock xs : List α) (p : xs.Perm stock) (h : xs.length = n) :
    Fits (List.replicate n stock) xs := by
  have sub := p.subset
  clear p
  induction n generalizing xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero h
    subst xs
    exact True.intro
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.replicate_succ,Fits]
      have hm := List.cons_subset.mp sub
      exact ⟨hm.1,ih xs (Nat.succ.inj h) hm.2⟩

theorem enabled_iff_late_filter (g : Graph α) (stock xs : List α) :
    (assignments g stock true).describes xs ↔
      (assignments (List.replicate stock.length stock) stock false).describes xs ∧ Fits g xs := by
  simp only [describes_assignments,Valid]
  exact ⟨fun h => ⟨⟨h.1,unrestricted _ _ _ h.1 h.1.length_eq⟩,h.2⟩,
         fun h => ⟨h.1.1,h.2⟩⟩

end Joint.Matching
