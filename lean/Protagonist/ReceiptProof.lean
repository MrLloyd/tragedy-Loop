import Protagonist.Receipt
import Protagonist.ModuleAddress
import Protagonist.ReceiptBatch

namespace Joint.Receipt
open Rule Machine
set_option maxRecDepth 10000
set_option maxHeartbeats 1100000

theorem ticks (p : Nat) (xs : List Nat) (n : Nat) :
    (List.replicate n "选择").foldl tick (p,xs) = (p,xs ++ List.replicate n p) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    change (List.replicate n "选择").foldl tick (p,xs ++ [p]) = _
    rw [ih,List.append_assoc,List.replicate_succ]
    rfl

theorem more_marks {xs ys : List Msg} {p a b n : Nat} {prior : List Nat}
    (haveOld : marks xs = (p,prior)) (small : a + b ≤ 1)
    (shape : kinds ys = List.replicate a "盘面" ++ List.replicate n "选择" ++
      List.replicate b "盘面") :
    marks (xs ++ ys) = (p+a+b,prior ++ List.replicate n (p+a)) := by
  have split : kinds (xs ++ ys) = kinds xs ++ kinds ys := by simp [kinds]
  unfold marks at *
  rw [split,List.foldl_append,haveOld,shape,List.foldl_append,List.foldl_append]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
    simp [List.replicate_succ,tick,ticks]

theorem bound {ns : List Nat} {i} (mem : i ∈ indices ns) : i < ns.length := by
  obtain ⟨⟨n,k⟩,seen,eq⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp eq
  simpa using (List.mem_zipIdx seen).2.1

theorem added (ns : List Nat) (n : Nat) :
    indices (ns ++ [n]) = indices ns ++ List.replicate n ns.length := by
  simp [indices,List.zipIdx_append]

theorem self_pair {xs : List Nat} {f : Nat → Nat} {x}
    (mem : x ∈ xs.zip (xs.map f)) : x.2 = f x.1 := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at mem
    rcases mem with rfl|mem
    · rfl
    exact ih mem

def Valid (h : Target) (s : State) :=
  ∃ p : Nat, ∃ f : Nat → Nat, (∀ i j, i ≤ j → f i ≤ f j) ∧ (∀ i, f i ≤ p) ∧
    ∀ vk ∈ h.zipIdx, marks (visible s vk.1.seat) =
      (p,(indices (groupColumn (groupsOf h s) vk.2)).map f)

theorem transfer {h : Target} {s : State} (ok : Valid h s) (hit : exactView h s = true) :
    keep h = true := by
  obtain ⟨p,f,mono,_,rows⟩ := ok
  have each (x) (m : x ∈ h.flatMap pairs) : x.2 = f x.1 := by
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp m
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hv
    have seen : (v,k) ∈ h.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hk
    obtain ⟨one,two⟩ := of_decide_eq_true (List.all_eq_true.mp hit (v,k) seen)
    unfold pairs at mem
    rw [←one,←two,rows _ seen] at mem
    exact self_pair mem
  unfold keep
  split
  · refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => decide_eq_true ?_
    rw [each a ha,each b hb]
    exact mono _ _
  · rfl

theorem preserved {s u : State} {l : Label} {h : Target} {j root}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (ran : step Round.program s l = .ok u)
    (seats : h.all (fun v => ["0","1","2"].contains v.seat) = true)
    (old : Valid h s) : Valid h u := by
  obtain ⟨ms,log,a,b,small,shape⟩ := batch init reach ran
  obtain ⟨p,f,mono,top,prior⟩ := old
  let gs := groupsOf h s
  let g := fun i => if i < gs.length then f i else p+a
  refine ⟨p+a+b,g,?_,?_,?_⟩
  · intro i k le
    unfold g
    split <;> split <;> first | exact mono _ _ le | have := top i; omega
  · intro i
    unfold g
    split <;> have := top i <;> omega
  rintro ⟨v,k⟩ mem
  have atK : h[k]? = some v := List.mem_zipIdx_iff_getElem?.mp mem
  have belongs := List.mem_of_getElem? atK
  have seat : v.seat ∈ ModuleSupport.Delta.who :=
    List.mem_cons_of_mem _ (List.contains_iff_mem.mp (List.all_eq_true.mp seats v belongs))
  have prev : marks (visible s v.seat) =
      (p,(indices (groupColumn gs k)).map f) := prior _ mem
  have col : visible u v.seat = visible s v.seat ++ (project v.seat ms).map canon := by
    simp [visible,log]
  let ns := (h.map Joint.View.seat).map (fun i => Action.arity i ms)
  have lookup : ns[k]? = some (Action.arity v.seat ms) := by simp [ns,atK]
  have groups : groupsOf h u = gs ++ (if ns.any (· != 0) then [ns] else []) := by
    simp only [groupsOf,Rule.Protocol.choiceGroups,log,List.filterMap_append,
      List.filterMap_cons,List.filterMap_nil]
    by_cases yes : ns.any (· != 0) = true <;>
      simp only [ns,Action.arity] at yes ⊢ <;> simp only [yes,↓reduceIte] <;> rfl
  have same : (indices (groupColumn gs k)).map f = (indices (groupColumn gs k)).map g := by
    apply List.map_congr_left
    intro i hi
    have lt := bound hi
    simp only [groupColumn,List.length_map] at lt
    exact (if_pos lt).symm
  change marks (visible u v.seat) = (_, (indices (groupColumn (groupsOf h u) k)).map g)
  rw [col,more_marks prev small (shape _ seat),groups,same]
  split
  · have eq : groupColumn (gs ++ [ns]) k = groupColumn gs k ++ [Action.arity v.seat ms] := by
      simp [groupColumn,lookup]
    rw [eq,added,List.map_append,List.map_replicate]
    simp [groupColumn,g]
  · rename_i neg
    have zero : Action.arity v.seat ms = 0 := by
      apply Classical.byContradiction
      intro neq
      exact neg (List.any_eq_true.mpr ⟨_,List.mem_of_getElem? lookup,bne_iff_ne.mpr neq⟩)
    simp [zero]

theorem necessary {q : Query} {j root t ls} (init : Start q j root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true) :
    keep q.target = true := by
  by_cases seats : q.target.all (fun v => ["0","1","2"].contains v.seat) = true
  · refine transfer ?_ hit
    have path := replay_reach run
    clear hit run
    induction path with
    | initial =>
      refine ⟨0,fun _ => 0,fun _ _ _ => Nat.le_refl _,fun _ => Nat.le_refl _,?_⟩
      intro vk _
      simp [visible,groupsOf,ModuleSupport.start_log init,Rule.Protocol.choiceGroups,
        groupColumn,indices,marks,kinds]
    | extend path e ih => exact preserved init.1 path e seats ih
  · unfold keep; rw [if_neg seats]

end Joint.Receipt
