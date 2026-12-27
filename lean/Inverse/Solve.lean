import Inverse.Code
import Inverse.Layers
import Inverse.Identity
import Inverse.Observation

namespace Inverse
open Rule Rule.Machine Lean

def start (c : Json) := Flow.beginGame Round.program Round.extra c

/-- 原定义，直接量化配置文本、制作谓词和归纳可达关系。 -/
def Solution (a : Audience) (h key : String) : Prop :=
  ∃ w c r s t, Json.parse w = .ok c ∧ Casting.decode c = .ok r ∧
    Casting.Valid r ∧ start c = .ok s ∧ Reach Round.program s t ∧
    observeHistory a c t = .ok h ∧ scriptKey r = key

structure Witness where
  key : String
  config : Json

abbrev Hits := List (Result Witness)

def checkState (a : Audience) (h : String) (c : Json) (r : Row) (t : State) : Hits :=
  match observeHistory a c t with
  | .error e => [.error e]
  | .ok v => if v = h then [.ok ⟨scriptKey r,c⟩] else []

def scan (a : Audience) (h : String) (k : Nat) (c : Json) : Hits :=
  match Casting.parse c with
  | .error _ => []
  | .ok r =>
    match start c with
    | .error e => [.error e]
    | .ok s => (layer Round.program s k).flatMap (checkState a h c r)

def cell (a : Audience) (h : String) (n k : Nat) : Hits :=
  match Json.parse (decode n) with
  | .error _ => []
  | .ok c => scan a h k c

def roundHits (a : Audience) (h : String) (d : Nat) : Hits :=
  (List.range (d+1)).flatMap fun n => cell a h n (d-n)

def found (xs : Hits) (key : String) := ∃ c, Except.ok (Witness.mk key c) ∈ xs

theorem scan_iff {a h k c key} :
    found (scan a h k c) key ↔ ∃ r s t, Casting.parse c = .ok r ∧ start c = .ok s ∧
      t ∈ layer Round.program s k ∧ observeHistory a c t = .ok h ∧ scriptKey r = key := by
  unfold scan found
  cases hr : Casting.parse c with
  | error => simp
  | ok r =>
    cases hs : start c with
    | error => simp
    | ok s =>
      have hit (t : State) (j : Json) :
          Except.ok (Witness.mk key j) ∈ checkState a h c r t ↔
          observeHistory a c t = .ok h ∧ scriptKey r = key ∧ j = c := by
        unfold checkState
        cases hv : observeHistory a c t with
        | error => simp
        | ok v =>
          by_cases e : v = h
          · simp [e,eq_comm]
          · simp [e]
      simp only [List.mem_flatMap,hit]
      simp
      constructor
      · rintro ⟨_,t,ht,hv,he,_⟩
        exact ⟨t,ht,hv,he⟩
      · rintro ⟨t,ht,hv,he⟩
        exact ⟨c,t,ht,hv,he,rfl⟩

theorem all_cells {a h key} : (∃ n k, found (cell a h n k) key) ↔ Solution a h key := by
  constructor
  · rintro ⟨n,k,hk⟩
    unfold cell at hk
    cases hw : Json.parse (decode n) with
    | error => simp [hw,found] at hk
    | ok c =>
      rw [hw] at hk
      obtain ⟨r,s,t,hr,hs,ht,hv,he⟩ := scan_iff.mp hk
      exact ⟨decode n,c,r,s,t,hw,(Casting.legal_iff c r |>.mp hr).1,
        (Casting.legal_iff c r |>.mp hr).2,hs,layers_iff.mp ⟨k,ht⟩,hv,he⟩
  · rintro ⟨w,c,r,s,t,hw,hd,hv,hs,ht,ho,he⟩
    obtain ⟨k,hk⟩ := layers_iff.mpr ht
    refine ⟨encode w,k,?_⟩
    unfold cell
    rw [decode_encode,hw]
    exact scan_iff.mpr ⟨r,s,t,(Casting.legal_iff c r).mpr ⟨hd,hv⟩,hs,hk,ho,he⟩

theorem exact_solution {a h key} : (∃ d, found (roundHits a h d) key) ↔ Solution a h key := by
  rw [← all_cells]
  constructor
  · rintro ⟨d,c,hc⟩
    obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hc
    exact ⟨n,d-n,c,hn⟩
  · rintro ⟨n,k,c,hc⟩
    refine ⟨n+k,c,List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩⟩
    simpa [Nat.add_sub_cancel_left] using hc

def keys : Hits → List String
  | [] => []
  | .error _ :: xs => keys xs
  | .ok w :: xs =>
    let rest := keys xs
    if w.key ∈ rest then rest else w.key :: rest

theorem unique_keys (xs : Hits) : (keys xs).Nodup := by
  induction xs with
  | nil => simp [keys]
  | cons x xs ih =>
    cases x with
    | error => exact ih
    | ok w => by_cases h : w.key ∈ keys xs <;> simp [keys,h,ih]

theorem mem_keys (xs : Hits) (k : String) : k ∈ keys xs ↔ found xs k := by
  induction xs with
  | nil => simp [keys,found]
  | cons x xs ih =>
    cases x with
    | error => simpa [keys,found] using ih
    | ok w =>
      unfold found at *
      simp only [keys,List.mem_cons,Except.ok.injEq]
      cases w with
      | mk key c =>
        simp only [Witness.mk.injEq]
        rw [show (∃ j, k = key ∧ j = c ∨ Except.ok (Witness.mk k j) ∈ xs) ↔
          k = key ∨ k ∈ keys xs by rw [ih]; simp [exists_or]]
        by_cases he : key ∈ keys xs
        · simp [he]; intro e; exact e.symm ▸ he
        · simp [he]

theorem output_exact {a h key} :
    (∃ d, key ∈ keys (roundHits a h d)) ↔ Solution a h key := by
  simp only [mem_keys, exact_solution]

/-- 可选的起始文本只增加访问格。每个阶段仍计算完整对角线。 -/
def stage (a : Audience) (h : String) (starts : List String) (d : Nat) : Hits :=
  (List.range (d+1)).flatMap fun i =>
    roundHits a h i ++ starts.flatMap fun w => cell a h (encode w) i

theorem stage_iff {a h ws d key} :
    key ∈ keys (stage a h ws d) ↔
    ∃ i, i ≤ d ∧ (found (roundHits a h i) key ∨
      ∃ w ∈ ws, found (cell a h (encode w) i) key) := by
  rw [mem_keys]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hc
    refine ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),?_⟩
    rcases List.mem_append.mp hx with hl | hr
    · exact .inl ⟨c,hl⟩
    · obtain ⟨w,hw,hh⟩ := List.mem_flatMap.mp hr
      exact .inr ⟨w,hw,c,hh⟩
  · rintro ⟨i,hi,(⟨c,hc⟩ | ⟨w,hw,c,hc⟩)⟩
    · exact ⟨c,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_append_left _ hc⟩⟩
    · exact ⟨c,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,hc⟩)⟩⟩

theorem solve_exact {a h key} (ws : List String) :
    (∃ d, key ∈ keys (stage a h ws d)) ↔ Solution a h key := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨i,_,hi⟩ := stage_iff.mp hd
    rcases hi with hi | ⟨w,_,hw⟩
    · exact exact_solution.mp ⟨i,hi⟩
    · exact all_cells.mp ⟨encode w,i,hw⟩
  · intro hs
    obtain ⟨d,hd⟩ := exact_solution.mpr hs
    exact ⟨d,stage_iff.mpr ⟨d,Nat.le_refl _,.inl hd⟩⟩

theorem persists {a h ws d e key} (le : d ≤ e)
    (hit : key ∈ keys (stage a h ws d)) : key ∈ keys (stage a h ws e) := by
  obtain ⟨i,hi,hx⟩ := stage_iff.mp hit
  exact stage_iff.mpr ⟨i,Nat.le_trans hi le,hx⟩
end Inverse
