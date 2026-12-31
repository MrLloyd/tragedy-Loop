import Protagonist.ActionFactor

namespace Joint.Action
open Rule Rule.Machine Rule.Space

/-- 只看本人下一封有关消息的前两项，未索取任何落点。 -/
def demanded (x : Horizon) (p k : String) (i : Nat) :=
  (x.seats.zip x.pending).zipIdx.all fun ((who,(msgs,_)),_) =>
    who != p || msgs.head?.any fun m => m.1 == "暗置" && m.2.take 2 == [k,toString i]

theorem demanded_of_agrees {x p k i z}
    (h : agrees x [⟨[p],"暗置",[k,toString i,z]⟩] = true) :
    demanded x p k i = true := by
  apply List.all_eq_true.mpr
  rintro ⟨⟨who,msgs,counts⟩,j⟩ seen
  by_cases eq : who = p
  · subst who
    obtain ⟨used,_⟩ := of_decide_eq_true (List.all_eq_true.mp h ((p,msgs,counts),j) seen)
    have got : receipts p [⟨[p],"暗置",[k,toString i,z]⟩] = [("暗置",[k,toString i,z])] := by
      simp [receipts,project,relevant,canon]
    rw [got] at used
    obtain ⟨tail,rfl⟩ := used
    simp
  · simp [eq]

theorem hidden {x : Horizon} {p : String} (no : p ∉ x.seats) (args : List String) :
    agrees x [⟨[p],"暗置",args⟩] = true := by
  have empty : group x.seats [⟨[p],"暗置",args⟩] = [] := by
    unfold group
    rw [if_neg]
    simp [arity,project]
  unfold agrees
  rw [empty]
  apply List.all_eq_true.mpr
  rintro ⟨⟨who,msgs,counts⟩,j⟩ seen
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp seen)
  have ne : who ≠ p := by
    rintro rfl
    exact no (List.of_mem_zip mem).1
  simp [receipts,project,ne,Ne.symm ne,groupColumn]

/-- 有直接的正式表达依据时，未授权的原主整支通过。一个授权实例只核其本人的回执。 -/
def cardTest (x : Horizon) (s : State) (n : Normal) (vs : List V) : Bool :=
  if n.node.effect.pre == [] && n.node.effect.messages == play then
    match n.binding,vs with
    | .separate (w+1) _ _, .pair (.key "席" p) (.pair (.key "牌" k) (.n i)) :: tail =>
      if p ∉ x.seats then true else
        match w,tail with
        | 0,[.key "位置" z] => agrees x [⟨[p],"暗置",[k,toString i,z]⟩]
        | _,_ => supports x s n vs
    | _,_ => supports x s n vs
  else supports x s n vs

theorem cardTest_eq (x s n vs) : cardTest x s n vs = supports x s n vs := by
  unfold cardTest
  split
  · rename_i guard
    simp only [Bool.and_eq_true,beq_iff_eq] at guard
    split
    · rename_i w a b p k i tail hn
      split
      · rename_i outside
        unfold supports
        split
        · rfl
        · rename_i ms hit
          obtain ⟨args,rfl⟩ := many_play hn guard.1 guard.2 hit
          exact (hidden outside args).symm
      · split
        · rename_i z
          unfold supports
          have eq := one_play s hn guard.1 guard.2 p k i z
          unfold card place at eq
          rw [eq]
        · rfl
    · rfl
  · rfl

def single : List V → Bool
  | [.key "位置" _] => true
  | _ => false

def leftOK (x : Horizon) (n : Normal) (right : List (List V)) : List V → Bool :=
  let acting := n.node.effect.pre == [] && n.node.effect.messages == play && right.all single
  fun hand =>
    if acting then
      match n.binding,hand with
      | .separate 1 _ _,[.pair (.key "席" p) (.pair (.key "牌" k) (.n i))] => demanded x p k i
      | _,_ => true
    else true

theorem left_needed {x s n right hand ys} (pos : ys ∈ right)
    (ok : supports x s n (hand ++ ys) = true) : leftOK x n right hand = true := by
  unfold leftOK
  split
  · rename_i guard
    simp only [Bool.and_eq_true,beq_iff_eq] at guard
    split
    · rename_i a b p k i hn
      have valid := List.all_eq_true.mp guard.2 ys pos
      unfold single at valid
      split at valid <;> try contradiction
      rename_i z
      have eq := one_play s hn guard.1.1 guard.1.2 p k i z
      unfold card place at eq
      simp only [List.cons_append,List.nil_append,supports,eq] at ok
      exact demanded_of_agrees ok
    · rfl
  · rfl

/-- 已执行标签先按本正规形的模式投影。未决实参只和旧实参比较，无需先拼标签。 -/
def visitedRows (mode : Mode) (visited : List Label) :=
  (visited.filter (·.mode == mode)).map Label.values

theorem fresh_values (mode : Mode) (visited : List Label) (vs : List V) :
    decide (vs ∉ visitedRows mode visited) = decide (Label.mk mode vs ∉ visited) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,visitedRows,List.mem_map,List.mem_filter,beq_iff_eq]
  apply not_congr
  constructor
  · rintro ⟨⟨m,values⟩,⟨seen,rfl⟩,rfl⟩
    exact seen
  · exact fun seen => ⟨_,⟨seen,rfl⟩,rfl⟩

def pairs (x : Horizon) (s : State) (n : Normal) (visited : List Label)
    (left right : List (List V)) :=
  let allowed := leftOK x n right
  let seen := visitedRows n.mode visited
  left.flatMap fun hand =>
    if allowed hand then
      (right.filter fun ys => decide (hand ++ ys ∉ seen) &&
        cardTest x s n (hand ++ ys)).map (hand ++ ·)
    else []

theorem pairs_eq (x s n visited left right) :
    pairs x s n visited left right =
      (left.flatMap fun xs => right.map (xs ++ ·)).filter fun vs =>
        decide (Label.mk n.mode vs ∉ visited) && supports x s n vs := by
  simp only [pairs,List.filter_flatMap,List.filter_map,Function.comp_def,cardTest_eq,fresh_values]
  congr 1
  funext xs
  split
  · rfl
  · rename_i bad
    symm
    apply List.map_eq_nil_iff.mpr
    exact List.filter_eq_nil_iff.mpr fun _ pos ok =>
      bad (left_needed pos (Bool.and_eq_true_iff.mp ok).2)

end Joint.Action
