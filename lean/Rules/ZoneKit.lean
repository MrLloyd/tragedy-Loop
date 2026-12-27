import Rules.ZoneBase
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine

def special : V → Bool
  | .pair _ (.pair (.key _ k) _) => bonus k
  | _ => false
def wanted (p : String) : V → Bool
  | .pair (.key _ owner) (.pair (.key _ k) _) => owner == p && k == granted p
  | _ => false

def count (p : String) (ids : List V) := (ids.filter (wanted p)).length

def ValidId (m : V) (ids : List V) (active : List String) (id : V) :=
  (∃ p ∈ active, p ∈ players ∧ id ∈ bases p (m == .key "模组" "AHR")) ∨
  (∃ p ∈ players, ∃ n, id = ident p (granted p) n ∧ 0 < n ∧ n ≤ count p ids)
structure Kit (m : V) (active : List String) (ids : List V) : Prop where
  unique : ids.Nodup
  valid : ∀ i ∈ ids, ValidId m ids active i

theorem basic_extra (p : String) : bonus (granted p) = true := by
  unfold granted; split <;> decide

theorem kit_empty (m : V) (active : List String) : Kit m active [] := ⟨by simp,by simp⟩

theorem special_base {p id ahr} (h : id ∈ bases p ahr) : special id = false := by
  obtain ⟨_,_,_,_,_,rfl,_,_,none,_⟩ := base_index h
  exact none

theorem special_bonus (p : String) (n : Nat) : special (ident p (granted p) n) = true :=
  basic_extra p

theorem count_fresh (p : String) (n : Nat) (xs : List V) :
    count p (ident p (granted p) n :: xs) = count p xs + 1 := by
  simp [count,List.filter_cons,wanted,ident]

theorem ValidId.grow {m ids active id more owners}
    (good : ValidId m ids active id) (inc : active ⊆ owners)
    (larger : ∀ p, count p ids ≤ count p more) : ValidId m more owners id := by
  rcases good with ⟨p,h,hp,x⟩|⟨p,hp,n,x,a,b⟩
  · exact .inl ⟨p,inc h,hp,x⟩
  · exact .inr ⟨p,hp,n,x,a,Nat.le_trans b (larger _)⟩

theorem Kit.issue {m ids active p} (kit : Kit m active ids) (hp : p ∈ players) :
    Kit m active (ident p (granted p) (count p ids+1) :: ids) := by
  constructor
  · rw [List.nodup_cons]
    refine ⟨?_,kit.unique⟩
    intro old
    rcases kit.valid _ old with ⟨q,_,_,h⟩ | ⟨q,_,n,eq,_,bound⟩
    · exact Bool.false_ne_true ((special_base h).symm.trans (special_bonus p _))
    · simp only [ident,V.pair.injEq,V.key.injEq,V.n.injEq] at eq
      obtain ⟨⟨_,rfl⟩,_,rfl⟩ := eq
      omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · exact .inr ⟨_,hp,_,rfl,Nat.succ_pos _,by rw [count_fresh]; exact Nat.le_refl _⟩
    · apply (kit.valid x tail).grow (by exact fun _ h => h)
      intro q
      unfold count
      rw [List.filter_cons]
      split <;> simp

theorem Kit.base {m ids active p} (kit : Kit m active ids) (hp : p ∈ players) (prior : p ∉ active) :
    Kit m (p::active) (ids ++ bases p (m == .key "模组" "AHR")) := by
  constructor
  · rw [List.Nodup,List.pairwise_append]
    have distinct := List.all_eq_true.mp (List.all_eq_true.mp base_distinct p hp)
      (m == V.key "模组" "AHR") (by cases (m == V.key "模组" "AHR") <;> simp)
    refine ⟨kit.unique,List.Pairwise.of_map (S := Ne) faceNumber (fun _ _ h eq => h (congrArg _ eq)) (of_decide_eq_true distinct),?_⟩
    intro x old y fresh eq
    subst y
    rcases kit.valid x old with ⟨q,mq,_,h⟩|⟨q,_,n,rfl,_⟩
    · obtain ⟨_,_,_,_,_,a,_⟩ := base_index h
      obtain ⟨_,_,_,_,_,b,_⟩ := base_index fresh
      have same : q = p := (V.key.inj (V.pair.inj (a.symm.trans b)).1).2
      exact prior (same ▸ mq)
    · exact Bool.false_ne_true ((special_base fresh).symm.trans (special_bonus q n))
  · intro x hx
    rcases List.mem_append.mp hx with old|new
    · apply (kit.valid x old).grow (fun _ h => List.mem_cons_of_mem _ h)
      intro q; simp [count]
    · exact .inl ⟨p,List.mem_cons_self ..,hp,new⟩

theorem Kit.stock {m ids active} (kit : Kit m active ids) : Kit m [] (ids.filter special) := by
  refine ⟨kit.unique.filter _,?_⟩
  intro x h
  obtain ⟨old,extra⟩ := List.mem_filter.mp h
  rcases kit.valid _ old with ⟨_,_,_,base⟩|⟨p,hp,n,rfl,a,b⟩
  · exact False.elim (Bool.false_ne_true ((special_base base).symm.trans extra))
  · have eq : (ids.filter special).filter (wanted p) = ids.filter (wanted p) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro id _
      cases e : wanted p id
      · simp
      · have ok : special id = true := by
          unfold wanted at e
          split at e <;> try contradiction
          obtain ⟨_,same⟩ := Bool.and_eq_true_iff.mp e
          simp only [special,beq_iff_eq.mp same,basic_extra]
        simp [ok]
    exact .inr ⟨_,hp,n,rfl,a,by simpa only [count,eq] using b⟩

end Rule.Zone
