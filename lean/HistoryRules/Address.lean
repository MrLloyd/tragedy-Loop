import HistoryRules.Track
import Space.CostEdges

/-! A2。地址索引包含同址所有守卫和分支，不先按候选的当前守卫选定一行。 -/
namespace HistoryRules.Frame
open Rule Rule.Machine Rule.Control Rule.Space.Cost

def offerCode : Offer → List E
  | .auto => []
  | .draw xs => [xs]
  | .select who xs => [who,xs]
  | .matchRows who n xs ys => [who,n,xs,ys]
  | .words who n xs => [who,n,xs]

def exitCode : Exit → List E
  | .push _ | .pop => []
  | .ret x | .endGame x => [x]

def code (publish : E) (n : Node) : List E :=
  [n.guard,n.talk,n.effect.messages,publish] ++ offerCode n.offer ++
    n.effect.pre.map Prod.snd ++ n.effect.patch.map Prod.snd ++
    n.effect.exits.flatMap (fun row => row.1 :: exitCode row.2)

def table (p : Program) : Index :=
  let idx := index p.library
  p.nodes.map fun n => (n.key,compact ((code p.publish n).flatMap (deps idx)))

def select (idx : Index) : Cursor → Fields
  | .live (.run f) _ => compact ((idx.filter fun x => x.1 == f.address).flatMap Prod.snd)
  | _ => []

def Covered (p : Program) (ks : Fields) (n : Node) : Prop :=
  ∀ e ∈ code p.publish n, deps (index p.library) e ⊆ ks

theorem selected {p : Program} {ks : Fields} {f tail}
    (sub : select (table p) (.live (.run f) tail) ⊆ ks)
    {n} (mem : n ∈ p.nodes.filter (·.key == f.address)) : Covered p ks n := by
  obtain ⟨hn,key⟩ := List.mem_filter.mp mem
  intro e he k hk
  apply sub
  rw [select,mem_compact]
  exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem (f :=
    fun n => (n.key,compact ((code p.publish n).flatMap (deps (index p.library))))) hn,key⟩,
    mem_compact.mpr (List.mem_flatMap.mpr ⟨e,he,hk⟩)⟩

theorem Covered.eval {p ks n} (c : Covered p ks n) {x y} (q : Agree ks x y)
    (env : Row) (e : E) (he : e ∈ code p.publish n) :
    Rule.eval p.library (restrict p.schema n.point x) env e =
      Rule.eval p.library (restrict p.schema n.point y) env e :=
  restrict_eval q p n.point env e (c e he)

private theorem offer_match {p : Program} {ks x y} (q : Agree ks x y) (env : Row) (pt : Nat) (o : Offer)
    (used : ∀ e ∈ offerCode o, deps (index p.library) e ⊆ ks) :
    bindOffer p.library (restrict p.schema pt x) env o =
      bindOffer p.library (restrict p.schema pt y) env o := by
  have same := fun e he => restrict_eval q p pt env e (used e he)
  cases o <;> simp only [offerCode,List.forall_mem_cons] at same
  · rfl
  · simp only [bindOffer,same.1,same.2.1]
  · simp only [bindOffer,same.1]
  · simp only [bindOffer,same.1,same.2.1,same.2.2.1,same.2.2.2.1]
  · simp only [bindOffer,same.1,same.2.1,same.2.2.1]

theorem filter_eq {α : Type} {xs : List α} {f g : α → Result Bool}
    (eq : ∀ x ∈ xs, f x = g x) : xs.filterM f = xs.filterM g := by
  have h (acc : List α) : List.filterAuxM f xs acc = List.filterAuxM g xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filterAuxM,List.filterAuxM,eq x List.mem_cons_self]
      simp only [fun l => ih (fun _ h => eq _ (List.mem_cons_of_mem _ h)) l]
  unfold List.filterM
  rw [h]

theorem resolve_match {p : Program} {ks x y} (q : Agree ks (snapshot x) (snapshot y))
    (f : Frame) (tail : List Work)
    (sub : select (table p) (.live (.run f) tail) ⊆ ks) {n}
    (ok : resolve p x f tail = .ok n) :
    resolve p y f tail = .ok n ∧ Covered p ks n.node := by
  let test := fun s (nd : Node) => do
    truth (← eval p.library (restrict p.schema nd.point (snapshot s)) f.env nd.guard)
  have checks : (p.nodes.filter (·.key == f.address)).filterM (test x) =
      (p.nodes.filter (·.key == f.address)).filterM (test y) := by
    apply filter_eq
    intro nd m
    simp only [test,(selected sub m).eval q f.env nd.guard (by simp [code])]
  unfold resolve at ok ⊢
  obtain ⟨bs,filtered,h⟩ := ok_bind ok
  obtain ⟨nd,single,h⟩ := ok_bind h
  have c := selected sub (filter_subset filtered (unique_mem single))
  have hit : (p.nodes.filter (·.key == f.address)).filterM (test y) = .ok bs :=
    checks.symm.trans filtered
  have talk := c.eval q f.env nd.talk (by simp [code])
  have offer := offer_match (p := p) q f.env nd.point nd.offer
    (fun e he => c e (by simp [code,he]))
  constructor
  · rw [hit]
    simp only [Bind.bind,Except.bind,single,← talk,← offer]
    exact h
  · obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨⟨_,_,_⟩,_,h⟩ := ok_bind h
    simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact c

theorem normalize_match {p : Program} {a ks s t n} (r : Related a ks s t)
    (sub : select (table p) s.pc ⊆ ks) (ok : normalize p s = .ok (some n)) :
    normalize p t = .ok (some n) ∧ Covered p ks n.node := by
  cases pc : s.pc with
  | finish => simp [normalize,pc] at ok
  | live w tail =>
    cases w with
    | together | resume => simp [normalize,pc] at ok
    | run f =>
      rw [pc] at sub
      cases h : resolve p s f tail with
      | error => simp [normalize,pc,h,Except.map] at ok
      | ok m =>
        simp [normalize,pc,h,Except.map] at ok
        subst m
        obtain ⟨eq,c⟩ := resolve_match (snapshots r) f tail sub h
        exact ⟨by simp [normalize,← r.pc,pc,eq,Except.map],c⟩

end HistoryRules.Frame
