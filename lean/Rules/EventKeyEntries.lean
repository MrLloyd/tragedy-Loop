import Rules.EventKeyArea

namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree Death
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def componentPath : List Way := [.right,.right,.right,.right,.left,.each,.left]
def groupPath := Way.each :: componentPath
def eventLeaf (e : E) (path : List Way) :=
  if path.isEmpty then sameE e Event.fresh
  else match e with
    | .call k (.bin .pair _ (.bin .pair x _)) =>
      decide (path = stampPath) && k == areaEffect.key && sameE x Event.fresh
    | _ => false

theorem event_tagged {lib s env ids n i x out}
    (links : AreaReady lib) (data : Frozen s ids n) (ix : env.lookup "当事序" = some (.n i))
    (shape : inspect eventLeaf x groupPath = true)
    (run : eval lib s env x = .ok out) :
    Tagged (.n (fresh ids n + i)) groupPath out := by
  refine inspect_ok (valid := fun r => r.lookup "当事序" = some (.n i)) ?_ ?_ shape ix run
  · intro a b ha hb x y r held
    simp only [List.lookup_cons,show ("当事序" == a) = false by simp [Ne.symm ha],
      show ("当事序" == b) = false by simp [Ne.symm hb],held]
  · intro r held arg path h v e
    have index : eval lib s r Event.slot = .ok (.n i) := by
      rw [Event.slot,Casting.v,eval.eq_2,held];rfl
    have source : eval lib s r Event.fresh = .ok (.n (fresh ids n + i)) :=
      eval_at_bin .add (fresh_exact data _ _) index
    unfold eventLeaf at h
    split at h
    · rename_i hnil
      rw [List.isEmpty_iff.mp hnil]
      rw [sameE_eq h,source] at e
      cases e; rfl
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rw [h.1.1]
    rw [h.1.2,sameE_eq h.2] at e
    exact area_tagged links source e

def fallbackBody := E.cond (Casting.empty (v "参数列")) (E.one .seq Event.idle) (v "参数列")
def wrapped (d : Formula) :=
  d.arg == "当事序" && match d.body with
    | .bind name raw rest => name == "参数列" && sameE rest fallbackBody && inspect eventLeaf raw groupPath
    | _ => false

theorem wrapped_tagged {d lib s ids n i out}
    (links : AreaReady lib) (data : Frozen s ids n) (ok : wrapped d = true)
    (run : eval lib s [(d.arg,.n i)] d.body = .ok out) :
    Tagged (.n (fresh ids n + i)) groupPath out := by
  obtain ⟨arg,h⟩ := Bool.and_eq_true_iff.mp ok
  rw [beq_iff_eq.mp arg] at run
  split at h <;> try contradiction
  rename_i name raw rest body
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [body,h.1.1,sameE_eq h.1.2,eval.eq_7] at run
  obtain ⟨r,made,b⟩ := ok_bind run
  rw [fallbackBody] at b
  rcases Event.Bound.cond_result b with stop | active
  · have chk : inspect eventLeaf Event.skip groupPath = true := by decide +kernel
    exact event_tagged (env := [("参数列",r),("当事序",V.n i)]) links data rfl chk stop
  · rw [v,eval.eq_2] at active
    cases active
    exact event_tagged links data rfl h.2 made

def following : Library :=
  Dusk.roots ++ Dusk.library ++ Death.flowLibrary ++ Stock.roots ++ Neighborhood.library ++ Flow.library
def scope := Event.recipes.flatMap Event.Recipe.formulae
def leaves := scope ++ following
def stageLib := [Event.plans,Event.getActors,Event.eligible] ++ leaves

theorem after_ready : AreaReady following := by
  let inner := Event.Evidence.suffix following areaEffect.key
  exact ⟨inner,Event.Evidence.suffix inner level.key,Event.Evidence.suffix inner gather.key,rfl,rfl,rfl⟩

def validEntry (d : Formula) :=
  d.key != areaEffect.key && d.key != Event.plans.key && d.key != Event.getActors.key &&
    d.key != Event.eligible.key && wrapped d

theorem all_entries : scope.all validEntry = true := by decide +kernel

theorem tail_ready {xs} (ok : xs.all validEntry = true) : AreaReady (xs ++ following) := by
  induction xs with
  | nil => exact after_ready
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b,c,r,l,g⟩ := ih tail
    simp only [validEntry,Bool.and_eq_true,bne_iff_ne] at head
    refine ⟨_,_,_,?_,l,g⟩
    rw [List.cons_append,locate,if_neg (by simpa using head.1.1.1.1)]
    exact r

theorem inside {xs : List Formula} {k} (ok : xs.all validEntry = true)
    (key : k ∈ xs.map Formula.key) :
    ∃ d rest, locate k (xs ++ following) = some (d,rest) ∧ wrapped d = true ∧ AreaReady rest := by
  induction xs with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    by_cases found : d.key = k
    · exact ⟨_,_,by rw [List.cons_append,locate,if_pos (beq_iff_eq.mpr found)],
        (Bool.and_eq_true_iff.mp head).2,tail_ready tail⟩
    · rw [List.map_cons,List.mem_cons] at key
      rw [List.cons_append,locate,if_neg (by simpa using found)]
      exact ih tail (key.resolve_left (Ne.symm found))

theorem recipe_link {k} (key : k ∈ scope.map Formula.key) :
    ∃ d rest, locate k stageLib = some (d,rest) ∧ wrapped d = true ∧ AreaReady rest := by
  have h := inside all_entries key
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp key
  have ed := List.all_eq_true.mp all_entries d mem
  simp only [validEntry,Bool.and_eq_true,bne_iff_ne] at ed
  unfold stageLib
  simp only [List.cons_append,List.nil_append,locate,beq_iff_eq,
    if_neg (Ne.symm ed.1.1.1.2),if_neg (Ne.symm ed.1.1.2),if_neg (Ne.symm ed.1.2)]
  exact h

end Rule.Source
