import Rules.ProgressFollow
import Finite.BatchIndependent
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting

theorem from_append {a b c x} (pair : Binary.apply .append a b = .ok c) (mem : Has x c) :
    Has x a ∨ Has x b := by
  cases a <;> try contradiction
  cases b <;> try contradiction
  cases pair
  rename_i k t xs g u ys
  obtain ⟨_,_,_,eq,here⟩ := mem
  cases eq
  have both : x ∈ xs ++ ys := by cases k <;> simpa [arrange] using here
  rcases List.mem_append.mp both with l|r
  · exact .inl ⟨_,_,_,rfl,l⟩
  · exact .inr ⟨_,_,_,rfl,r⟩

theorem accumulates {α : Type} {xs : List α} {a z : V} {f : V → α → Result V}
    (P : V → Prop) (start : P a) (done : xs.foldlM f a = .ok z)
    (next : ∀ u x v, x ∈ xs → P u → f u x = .ok v → P v) : P z := by
  induction xs generalizing a with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨b,made,rest⟩ := ok_bind done
    exact ih (next a x b (by simp) start made) rest (fun u x v hx => next u x v (by simp [hx]))

theorem from_cat {lib s env l r c x} (run : eval lib s env (E.cat l r) = .ok c) (mem : Has x c) :
    (∃ a, eval lib s env l = .ok a ∧ Has x a) ∨ (∃ b, eval lib s env r = .ok b ∧ Has x b) := by
  rw [E.cat,eval.eq_5] at run
  obtain ⟨a,e,rest⟩ := ok_bind run
  obtain ⟨b,u,p⟩ := ok_bind rest
  exact (from_append p mem).imp (fun z => ⟨a,e,z⟩) (fun z => ⟨b,u,z⟩)

theorem from_flat {lib s env item accName name src t body c x} (neq : item ≠ accName)
    (eq : name = accName)
    (run : eval lib s env (.fold item accName src (.empty .seq t) ((v name).cat body)) = .ok c)
    (mem : Has x c) : ∃ prev a out,
      eval lib s ((item,a)::(accName,prev)::env) body = .ok out ∧ Has x out := by
  subst name
  rw [eval.eq_8] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  have ne : (accName == item) = false := by simp [Ne.symm neq]
  refine accumulates (fun r => Has x r → _) ?_ rest ?_ mem
  · rintro ⟨_,_,_,h,m⟩; cases h; contradiction
  intro u y z _ ih e mz
  rcases from_cat e mz with ⟨r,b,seen⟩|⟨r,b,seen⟩
  · simp only [v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need,Except.ok.injEq] at b
    cases b
    exact ih seen
  · exact ⟨u,y,r,b,seen⟩

inductive Way where
  | left | right | each
  deriving DecidableEq

def follows : List Way → V → Prop
  | [],u => ∀ t xs, u = .many .seq t xs → Consistent xs
  | .left::rest,u => ∀ a b, u = .pair a b → follows rest a
  | .right::rest,u => ∀ a b, u = .pair a b → follows rest b
  | .each::rest,u => ∀ x, Has x u → follows rest x

def narrow : E → List Way → Bool
  | .lit (.many .seq _ []),_ => true
  | .cond _ yes no,way => narrow yes way && narrow no way
  | .un (.one .seq) _,[] => true
  | .un (.one .seq) x,.each::ds => narrow x ds
  | .bin .pair a _,.left::ds => narrow a ds
  | .bin .pair _ b,.right::ds => narrow b ds
  | .bin .append a b,.each::ds => narrow a (.each::ds) && narrow b (.each::ds)
  | .fold i a _ (.lit (.many .seq _ [])) (.bin .append (.var k) b),.each::ds =>
    i != a && k == a && narrow b (.each::ds)
  | _,_ => false

theorem narrow_sound {e ds} (ok : narrow e ds = true) {lib s env u}
    (run : eval lib s env e = .ok u) : follows ds u := by
  induction e,ds using narrow.induct generalizing env u with
  | case1 t ds =>
    rw [eval.eq_1] at run
    cases run
    cases ds with
    | nil =>
      rintro t xs h
      cases h
      simp [Consistent]
    | cons w ws =>
      cases w
      · intro a b h; contradiction
      · intro a b h; contradiction
      · rintro x ⟨_,_,_,h,m⟩; cases h; contradiction
  | case2 test a b ds ih ib =>
    rw [narrow,Bool.and_eq_true] at ok
    rw [eval.eq_6] at run
    obtain ⟨_,_,k⟩ := ok_bind run
    split at k <;> try contradiction
    split at k
    · exact ih ok.1 k
    · exact ib ok.2 k
  | case3 x =>
    rw [eval.eq_4] at run
    obtain ⟨_,_,h⟩ := ok_bind run
    cases h
    rintro t xs eq
    cases eq
    intro a b c h k
    simp only [List.mem_singleton] at h k
    exact (V.pair.inj (h.trans k.symm)).2
  | case4 x ds ih =>
    rw [narrow] at ok
    rw [eval.eq_4] at run
    obtain ⟨v,h,k⟩ := ok_bind run
    cases k
    rintro z ⟨_,_,_,e,m⟩
    cases e
    rw [List.mem_singleton] at m
    exact m.symm ▸ ih ok h
  | case5 a b ds ih =>
    rw [narrow] at ok
    rw [eval.eq_5] at run
    obtain ⟨_,h,z⟩ := ok_bind run
    obtain ⟨_,_,k⟩ := ok_bind z
    cases k
    rintro x y p; cases p
    exact ih ok h
  | case6 a b ds ih =>
    rw [narrow] at ok
    rw [eval.eq_5] at run
    obtain ⟨_,_,z⟩ := ok_bind run
    obtain ⟨_,h,k⟩ := ok_bind z
    cases k
    rintro x y p; cases p
    exact ih ok h
  | case7 a b ds ih ib =>
    rw [narrow,Bool.and_eq_true] at ok
    intro x h
    rcases from_cat run h with ⟨_,made,m⟩|⟨_,made,m⟩
    · exact ih ok.1 made x m
    · exact ib ok.2 made x m
  | case8 i a src t k b ds ih =>
    simp only [narrow,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    intro x h
    obtain ⟨_,_,_,e,mem⟩ := from_flat ok.1.1 ok.1.2 run h
    exact ih ok.2 e x mem
  | case9 e ds notMat =>
    rw [narrow] at ok <;> first | contradiction | assumption

def selection : List Way := [.right,.right,.right,.left]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem powers : narrow Round.powersTable (.each::.right::selection) = true := by decide +kernel

end Rule.Agree
