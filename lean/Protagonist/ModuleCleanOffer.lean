import Protagonist.ModuleCleanLib

/-! 正规可选域提供的值只能来自实际菜单。组合和单射各自保留列来源，
    并按 bindValues 的原切分点绑定左右列。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Machine Origin

def FromOffer (dom : Domain V) (binding : Bindings) :=
  ∀ xs ∈ dom.enumerate, ∀ r, bindValues binding xs = .ok r → BoundValues publishedSort r

theorem single_offer {t xs} (h : Good (.many .seq t xs)) :
    FromOffer (.rows (xs.map fun v => [v])) .one := by
  rw [Good,checks_many] at h
  intro row mem r b
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  cases b
  exact empty_bound.cons _ (List.all_eq_true.mp h x hx)

theorem many_offer {t xs} (n : Nat) (h : Good (.many .seq t xs)) :
    FromOffer (.power n xs) (.all t) := by
  rw [Good,checks_many] at h
  intro row mem r b
  cases b
  refine empty_bound.cons _ ?_
  rw [checks_many]
  exact List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (((power_iff _ _ _).mp mem).2 hx))

theorem dual_offer {t u xs ys} (n : Nat) (a : Good (.many .seq t xs)) (b : Good (.many .seq u ys)) :
    FromOffer (.cross (.choose n xs) (.inject n ys)) (.separate n t u) := by
  rw [Good,checks_many] at a b
  intro row mem r bind
  rw [Domain.enumerate] at mem
  obtain ⟨as,chosen,prod⟩ := List.mem_flatMap.mp mem
  obtain ⟨bs,inj,rfl⟩ := List.mem_map.mp prod
  obtain ⟨len,sub⟩ := (mem_selections n (uniq xs) as).mp chosen
  obtain ⟨_,_,sub'⟩ := (mem_injections n (uniq ys) bs (nodup_uniq _)).mp inj
  subst n
  simp [bindValues] at bind
  subst r
  refine (empty_bound.cons _ ?_).cons _ ?_
  · rw [checks_many]
    exact List.all_eq_true.mpr fun v m => List.all_eq_true.mp b _ ((mem_uniq ..).mp (sub' m))
  · rw [checks_many]
    exact List.all_eq_true.mpr fun v m => List.all_eq_true.mp a _ ((mem_uniq ..).mp (sub.subset m))

theorem checked_offer {s offer mode dom bind}
    (state : Stable s) (ok : checkedOffer offer = true)
    (read : bindOffer Round.program.library s [] offer = .ok (mode,dom,bind)) :
    FromOffer dom bind := by
  cases offer <;> simp only [bindOffer,SlotBridge.bindOK] at read
  case auto =>
    cases read
    intro xs mem r b
    cases List.mem_singleton.mp (show xs ∈ [[]] from mem)
    cases b;exact empty_bound
  case draw =>
    obtain ⟨_,one,t⟩ := read
    split at t <;> try contradiction
    cases t
    exact single_offer (safe_expr state ok empty_bound one)
  case select =>
    obtain ⟨_,_,_,_,_,one,t⟩ := read
    split at t <;> try contradiction
    cases t
    exact single_offer (safe_expr state ok empty_bound one)
  case words =>
    obtain ⟨_,_,_,_,_,_,t⟩ := read
    split at t <;> try contradiction
    obtain ⟨_,one,z⟩ := SlotBridge.bindOK.mp t
    split at z <;> try contradiction
    cases z
    exact many_offer _ (safe_expr state ok empty_bound one)
  case matchRows =>
    obtain ⟨_,_,_,_,_,_,t⟩ := read
    split at t <;> try contradiction
    obtain ⟨_,x,y⟩ := SlotBridge.bindOK.mp t
    split at y <;> try contradiction
    obtain ⟨_,v,z⟩ := SlotBridge.bindOK.mp y
    split at z <;> try contradiction
    cases z
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact dual_offer _ (safe_expr state a empty_bound x) (safe_expr state b empty_bound v)

theorem safe_input {j root s n l ms env mid raw old post wire}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (path : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (h : FromStep s n l ms env mid raw old post wire)
    (state : Stable (snapshot s)) : BoundValues publishedSort env := by
  have pc := Event.Evidence.pc_key init path norm
  obtain ⟨_,envEq,_,_,offer⟩ := resolve_necessary Invariant.installed_verify
    (Invariant.reachable_layout init path).1 (normalized_at pc norm)
  obtain ⟨xs,b,rfl⟩ := h.values
  change n.env = [] at envEq
  rw [envEq,List.append_nil]
  have node := List.all_eq_true.mp nodes_checked n.node h.node
  have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp node).1).1
  have rows := (Domain.accepts_iff _ _).mp
    (Bool.and_eq_true_iff.mp ((accepts_iff n l).mpr lab)).2
  exact checked_offer (state.projection _ _) check offer _ rows xs b

end Joint.ModuleSupport.Delta
