import Protagonist.ModuleCleanOffer

/-! 前写与后写严格取各自的原快照，授权投影只限制读域。
    更新按字段覆盖，落盘后另将完整新行加入既往列。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Machine Origin
set_option maxRecDepth 18000

def Listed (r : Row) := r.all fun p => checks publishedSort p.2

theorem listed_bound {r : Row} (ok : Listed r = true) : BoundValues publishedSort r := by
  intro k v h
  exact List.all_eq_true.mp ok (k,v) (RawSupport.lookup_mem h)

theorem installed {s post : Snapshot} {vals σ p}
    (state : Stable s) (good : Listed vals = true) (putOk : install σ p s vals = .ok post) :
    Stable post := by
  induction vals generalizing s with
  | nil => cases putOk;exact state
  | cons item xs ih =>
    obtain ⟨k,v⟩ := item
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp good
    rw [install] at putOk
    split at putOk <;> try contradiction
    split at putOk <;> try contradiction
    rename_i t eq
    refine ih ?_ more putOk
    obtain ⟨_,_,hit,a,b,_,frame⟩ := put_scope eq
    refine ⟨?_,a.symm ▸ state.2.1,?_⟩
    · intro i x found
      by_cases diff : i = k
      · subst i
        rw [hit] at found
        cases found
        exact ok
      · exact state.1 i x ((frame i diff).symm.trans found)
    · rw [b];exact state.2.2

theorem written {n s env xs ys}
    (state : Stable s) (input : BoundValues publishedSort env)
    (valid : List.all xs (fun w : String × E => checkedExpr w.2) = true)
    (read : writesAt Round.program n s env xs = .ok ys) :
    Listed ys = true := by
  unfold writesAt at read
  induction xs generalizing ys with
  | nil => cases read;rfl
  | cons x xs ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp valid
    rw [List.mapM_cons] at read
    obtain ⟨_,a,b⟩ := ok_bind read
    obtain ⟨_,c,d⟩ := ok_bind a
    obtain ⟨_,e,f⟩ := ok_bind b
    cases d;cases f
    exact Bool.and_eq_true_iff.mpr ⟨safe_expr (state.projection _ _) ok input c,ih more e⟩

variable {j : Lean.Json} {root s : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}

theorem safe_step (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (path : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (h : FromStep s n l ms env mid raw old post wire)
    (state : Stable (snapshot s)) : Stable post := by
  have input := safe_input init path norm lab h state
  have node := List.all_eq_true.mp nodes_checked n.node h.node
  simp only [checkedNode,Bool.and_eq_true] at node
  obtain ⟨_,read,put⟩ := h.before
  have next := installed state (written state input node.1.2 read) put
  obtain ⟨_,read,put⟩ := h.after
  exact installed next (written next input node.2 read) put

theorem stable_path (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (start : Stable (snapshot root)) (path : Reach Round.program root s) :
    Stable (snapshot s) := by
  induction path with
  | initial => exact start
  | extend pre edge ih =>
    obtain ⟨_,norm,lab,ran⟩ := edge_iff.mp edge
    obtain ⟨_,sent,_⟩ := EffectSupport.delta ran
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init pre norm lab sent
    have now := (safe_step init pre norm lab h ih).1
    rw [h.recorded ran]
    refine ⟨now,now,?_⟩
    simp only [snapshot,record,List.map_append,List.map_cons,List.map_nil]
    intro r mem
    rcases List.mem_append.mp mem with m|m
    · exact ih.2.2 r m
    · cases List.mem_singleton.mp m;exact now

theorem safe_start (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : ∀ r, Casting.parse j = .ok r → Listed r = true) : Stable (snapshot root) := by
  unfold Flow.beginGame at init
  obtain ⟨r,legal,x⟩ := ok_bind init
  obtain ⟨xs,batch,y⟩ := ok_bind x
  obtain ⟨_,installOk,row⟩ := ok_bind y
  cases row
  have all : Listed (r ++ Flow.seed ++ Round.extra) = true := by
    rw [List.append_assoc,Listed,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨safe r legal,constants_checked⟩
  have state : Stable ⟨r ++ Flow.seed ++ Round.extra,r ++ Flow.seed ++ Round.extra,[],[]⟩ :=
    ⟨listed_bound all,listed_bound all,by intro _ m;contradiction⟩
  have writes : Listed xs = true := by
    clear installOk y
    generalize Deal.initialWrites = ws at batch
    induction ws generalizing xs with
    | nil => cases batch;rfl
    | cons w ws ih =>
      rw [List.mapM_cons] at batch
      obtain ⟨_,a,b⟩ := ok_bind batch
      obtain ⟨_,_,c⟩ := ok_bind a
      obtain ⟨_,d,e⟩ := ok_bind c
      obtain ⟨_,f,g⟩ := ok_bind b
      cases e;cases g
      exact Bool.and_eq_true_iff.mpr ⟨safe_expr (state.projection _ _)
        (e := Casting.expr w.root) rfl empty_bound d,ih _ f⟩
  have now := (installed state writes installOk).1
  exact ⟨now,now,by intro _ m;contradiction⟩

end Joint.ModuleSupport.Delta
