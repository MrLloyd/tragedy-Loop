import Inverse.Opening
import Inverse.HistoryWire

/-! 串行差分在分号处截断。首盘只发普通字段与角色，没有标志行。
    证明走正式分行、盘面规范化和再读取全过程。 -/
namespace Inverse.PathEvidence
open Lean Rule

abbrev Lines := List (List String)
def stop (x _ : String) := x != ";"
def Clean (line : List String) : Prop :=
  ∃ body, line = body ++ [";"] ∧ ";" ∉ body ∧ line.head? ≠ some "标志"

private theorem split_more (rest : List String) (acc : Lines) (r : List String) :
    List.splitBy.loop stop rest ";" r acc =
      acc.reverse ++ [r.reverse ++ [";"]] ++ rest.splitBy stop := by
  have go (xs : List String) (b : String) (r : List String) (acc z : Lines) :
      List.splitBy.loop stop xs b r (acc ++ z) =
        z.reverse ++ List.splitBy.loop stop xs b r acc := by
    induction xs generalizing b r acc with
    | nil => simp [List.splitBy.loop]
    | cons x xs ih =>
      rw [List.splitBy.loop,List.splitBy.loop]
      split
      · exact ih _ _ _
      · exact ih _ _ (_ :: _)
  cases rest with
  | nil => simp [List.splitBy.loop,List.splitBy]
  | cons x xs =>
    rw [List.splitBy.loop,List.splitBy]
    have h : stop ";" x = false := rfl
    rw [h]
    exact (go xs x [] [] ((";" :: r).reverse :: acc)).trans (by simp)

private theorem split_piece (body rest : List String) (b : String) (r : List String)
    (hb : b ≠ ";") (clean : ";" ∉ body) :
    List.splitBy.loop stop (body ++ ";" :: rest) b r [] =
      [r.reverse ++ b :: (body ++ [";"])] ++ rest.splitBy stop := by
  have test : ∀ x, stop b x = true := fun x => by simp [stop,hb]
  induction body generalizing b r with
  | nil =>
    rw [List.nil_append,List.splitBy.loop,test]
    simp [split_more]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at clean
    rw [List.cons_append,List.splitBy.loop,test]
    simp only [ih x (b::r) (Ne.symm clean.1) clean.2 (fun y => by simp [stop,(Ne.symm clean.1)]),
      List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem split_lines {rows : Lines} (clean : ∀ line ∈ rows, Clean line) :
    rows.flatten.splitBy stop = rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨base,rfl,hb,_⟩ := clean _ List.mem_cons_self
    have tail := ih (fun line h => clean _ (List.mem_cons_of_mem _ h))
    rw [List.flatten_cons,List.append_assoc,List.singleton_append]
    cases base with
    | nil =>
      rw [List.nil_append,List.splitBy,split_more,tail]; rfl
    | cons b body =>
      simp only [List.mem_cons,not_or] at hb
      rw [List.cons_append,List.splitBy,split_piece _ _ _ _ (Ne.symm hb.1) hb.2,tail]
      rfl


theorem normalized_lines {rows : Lines} (clean : ∀ line ∈ rows, Clean line)
    {o} (ok : Observation.message ("盘面",rows.flatten) = .ok o) :
    ∃ sorted : Lines, sorted.Perm rows ∧ o = ("盘面",sorted.flatten) ∧
      sorted.flatten.splitBy stop = sorted := by
  change (do
    let vs ← ((rows.flatten).splitBy stop).mapM Observation.boardRow
    pure ("盘面",(vs.mergeSort (· ≤ ·)).flatten)) = Except.ok o at ok
  rw [split_lines clean] at ok
  obtain ⟨vs,ev,result⟩ := Space.Cost.ok_bind ok
  clear ok
  have same : vs = rows := by
    clear result

    induction rows generalizing vs with
    | nil => cases ev; rfl
    | cons r rs ih =>
      rw [List.mapM_cons] at ev
      obtain ⟨_,hr,ev⟩ := Space.Cost.ok_bind ev
      obtain ⟨_,tail,ev⟩ := Space.Cost.ok_bind ev
      cases ev
      rw [ih (fun l hl => clean _ (List.mem_cons_of_mem _ hl)) _ tail]
      have h := (clean _ List.mem_cons_self)
      unfold Observation.boardRow at hr
      by_cases yes : (r.getLast? == some ";" && r.contains "=") = true
      · simp only [yes,ite_true,Bind.bind,Except.bind,Pure.pure,Except.pure] at hr
        split at hr
        · exact False.elim (h.choose_spec.2.2 rfl)
        · cases hr; rfl
      · simp only [if_neg yes,Bind.bind,Except.bind,throw,MonadExcept.throw] at hr
        contradiction
  subst vs
  cases result
  have p : (rows.mergeSort (· ≤ ·)).Perm rows := List.mergeSort_perm _ _
  exact ⟨_,p,rfl,split_lines (fun l h => clean l (p.mem_iff.mp h))⟩

end Inverse.PathEvidence
