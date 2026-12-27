import Rules.Casting

namespace Inverse
open Rule

private def frame (s : String) := toString s.length ++ ":" ++ s

private def pack (xs : List String) : String :=
  String.join (xs.map frame)

private def sorted (xs : List String) := xs.mergeSort (· ≤ ·)

/-- F1 字段的类型由 Casting.layout 固定，任意文本均带长度。 -/
private def fieldCode (v : V) : String :=
  match v with
  | .n n => "n" ++ toString n
  | .b b => if b then "t" else "f"
  | .key _ s => "k" ++ frame s
  | .null _ => "-"
  | .just x => "+" ++ fieldCode x
  | .pair a b => "p" ++ pack [fieldCode a, fieldCode b]
  | .many _ _ xs => "l" ++ pack (xs.attach.map fun x => fieldCode x.val)
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals try omega
  have h := List.sizeOf_lt_of_mem x.property
  omega

private def sourceBag : V → List String
  | .pair _ (.pair _ (.pair _ (.many _ _ xs))) => sorted (xs.map fieldCode)
  | _ => []

/-- 合法制作中，多种可选来源必全部出现且不可省写。 -/
private def cardCode (cards : List V) (a : V) : String :=
  match a with
  | .pair name (.pair face (.pair area _)) =>
    let bag := sourceBag a
    let different := cards.any fun b =>
      match b with
      | .pair _ (.pair other _) =>
        let bs := sourceBag b
        face == other && !bs.isEmpty && bag != bs
      | _ => false
    pack [fieldCode name, fieldCode face, fieldCode area, if different then pack bag else ""]
  | _ => fieldCode a

/-- 只在 Casting.parse 成功后用于判同。名单与日历取映射，X 保持序列。 -/
def scriptKey (r : Row) : String :=
  pack (r.map fun (key, value) =>
    let body := match key, value with
      | "calendar", .many _ _ xs => pack (sorted (xs.map fieldCode))
      | "roster", .many _ _ xs => pack (sorted (xs.map (cardCode xs)))
      | _, _ => fieldCode value
    pack [key, body])

/-- F1 允许名单、日历各自重排，其他序列（特别是副线）保留原序。
    用在投影后时，日期比较的是抹去秘密说明的整条记录。 -/
inductive RowPermutation : Row → Row → Prop where
  | nil : RowPermutation [] []
  | same {a xs ys} : RowPermutation xs ys → RowPermutation (a :: xs) (a :: ys)
  | roster {k t us vs xs ys} : us.Perm vs → RowPermutation xs ys →
      RowPermutation (("roster",.many k t us) :: xs) (("roster",.many k t vs) :: ys)
  | calendar {k t us vs xs ys} : us.Perm vs → RowPermutation xs ys →
      RowPermutation (("calendar",.many k t us) :: xs) (("calendar",.many k t vs) :: ys)

private theorem sorted_perm {xs ys : List String} (h : xs.Perm ys) :
    sorted xs = sorted ys := by
  have increasing (zs : List String) : (sorted zs).Pairwise (· ≤ ·) := by
    have ok := List.sorted_mergeSort (le := fun a b : String => decide (a ≤ b))
      (by simp; exact fun _ _ _ => String.le_trans) (by simp; exact String.le_total) zs
    simpa [sorted] using ok
  have unique {as bs : List String} (p : as.Perm bs)
      (ha : as.Pairwise (· ≤ ·)) (hb : bs.Pairwise (· ≤ ·)) : as = bs := by
    induction as generalizing bs with
    | nil => simpa using p
    | cons a tail ih =>
      cases bs with
      | nil => simp at p
      | cons b rest =>
        obtain ⟨la,ta⟩ := List.pairwise_cons.mp ha
        obtain ⟨lb,tb⟩ := List.pairwise_cons.mp hb
        have ab : a ≤ b := by
          rcases List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self) with rfl|m
          · exact String.le_refl _
          · exact la b m
        have ba : b ≤ a := by
          rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with rfl|m
          · exact String.le_refl _
          · exact lb a m
        obtain rfl := String.le_antisymm ab ba
        rw [ih (List.Perm.cons_inv p) ta tb]
  exact unique ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))
    (increasing xs) (increasing ys)

private theorem card_order {xs ys : List V} (p : xs.Perm ys) (c : V) :
    cardCode xs c = cardCode ys c := by
  have any (f : V → Bool) : xs.any f = ys.any f := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    simp only [p.mem_iff]
  unfold cardCode
  split <;> first | rfl | simp only [any]

theorem scriptKey_perm {r t : Row} (h : RowPermutation r t) : scriptKey r = scriptKey t := by
  unfold scriptKey
  congr 1
  induction h with
  | nil => rfl
  | same tail ih => rw [List.map_cons,List.map_cons,ih]
  | calendar p tail ih =>
    simp only [List.map_cons,ih,sorted_perm (p.map fieldCode)]
  | @roster _ _ us vs _ _ p tail ih =>
    have eq : cardCode us = cardCode vs := funext (card_order p)
    simp only [List.map_cons,ih,eq,sorted_perm (p.map (cardCode vs))]

end Inverse
