import Space.SafetyCases
import Space.SafetyCompare

namespace Rule.Space.Safety
open Machine Control Cost

/-- 只识别有语法证据的非空因子。未命中的因子需单独证明。 -/
def strong : E → Bool
  | .lit (.many .seq _ (_::_)) => true
  | .un (.one .seq) _ => true
  | .bin .append x _ => strong x
  | .cond _ x y => strong x && strong y
  | _ => false

theorem strong_usable {lib s x} (ok : strong x = true) : Positive lib s x := by
  induction x using strong.induct <;> simp only [strong] at ok
  · exact positive_lit
  · exact positive_one
  · apply positive_cat
    exact ‹_ → Positive _ _ _› ok
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    apply positive_if
    · solve_by_elim
    · solve_by_elim
  · simp_all

def straight : Offer → Bool
  | .auto => true
  | .select who xs | .words who _ xs => strong who && strong xs
  | .draw xs => strong xs
  | .matchRows .. => false

theorem straight_usable {p s n} (ok : straight n.offer = true) : Usable p s n := by
  cases shape : n.offer <;> rw [shape] at ok
  · exact usable_auto shape
  · obtain ⟨people,xs⟩ := Bool.and_eq_true_iff.mp ok
    exact usable_select shape (strong_usable people) (strong_usable xs)
  · exact usable_draw shape (strong_usable ok)
  · contradiction
  · obtain ⟨people,xs⟩ := Bool.and_eq_true_iff.mp ok
    exact usable_words shape (strong_usable people) (strong_usable xs)

def direct : List (E × Machine.Exit) → Bool
  | [(g,.push _)] => sameE g (.b true)
  | [(g,.push _),(h,.push _)] => sameE h (.un .not g)
  | [(g,.push _),(h,.endGame w)] => sameE g (w.size.eq (.n 0)) && sameE h (.un .not g)
  | _ => false

theorem direct_connections {p s n} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (ok : direct n.effect.exits = true) : Connections p s n := by
  unfold direct at ok
  split at ok
  · rename_i g b eq
    rw [sameE_eq ok] at eq
    exact connect_next eq
  · rename_i g a h b eq
    rw [sameE_eq ok] at eq
    exact connect_fork verified full mem eq
  · rename_i g a h w eq
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
    rw [sameE_eq second,sameE_eq first] at eq
    exact connect_winner verified full mem eq
  · contradiction

def splitGuard : List Node → Bool
  | [a] => sameE a.guard (.b true)
  | [a,b] => a.point == b.point && (sameE a.guard (.un .not b.guard) || sameE b.guard (.un .not a.guard))
  | _ => false

theorem split_decided {p s k} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s))
    (ok : splitGuard (p.nodes.filter (·.key == k)) = true) : Decided p s k := by
  unfold splitGuard at ok
  split at ok
  · rename_i n only
    exact decided_single only (sameE_eq ok)
  · rename_i a b rows
    obtain ⟨pt,pair⟩ := Bool.and_eq_true_iff.mp ok
    exact decided_pair verified full rows (beq_iff_eq.mp pt)
      ((Bool.or_eq_true_iff.mp pair).symm.imp sameE_eq sameE_eq)
  · contradiction

def automaticCheck (p : Program) (k : String) : Bool :=
  let ns := p.nodes.filter (·.key == k)
  splitGuard ns && ns.all fun n => straight n.offer && direct n.effect.exits

theorem checked_progress {p s k} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (pc : s.pc = pcAt k)
    (ok : automaticCheck p k = true) : Progress p s := by
  obtain ⟨one,all⟩ := Bool.and_eq_true_iff.mp ok
  apply by_node verified full pc (split_decided verified full one)
  · intro n key on
    exact straight_usable (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all _ (List.mem_filter.mpr ⟨on.1,beq_iff_eq.mpr key⟩))).1
  · intro n key on
    exact direct_connections verified full on.1 (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all _ (List.mem_filter.mpr ⟨on.1,beq_iff_eq.mpr key⟩))).2

end Rule.Space.Safety
