import Rules.FriendlyReviewShift

namespace Rule.Friendly.Evidence.Log
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 7000
set_option maxHeartbeats 1050000

def stampAt (r : Row) := (r.lookup "loop",r.lookup "day",r.lookup "phase")
def plain (r : Row) : Snapshot := ⟨r,[],[],[]⟩
def argsAt (x : Pair) (i : Nat) : Row := [("前缀号",.n i),("候选项",encoded x)]
def onRow (lib : Library) (x : Pair) (i : Nat) (r : Row) :=
  eval lib (plain r) (argsAt x i) direct
def contribution (lib : Library) (x : Pair) (stamp : Option V × Option V × Option V)
    (i : Nat) (r : Row) : List V :=
  if stampAt r == stamp then (onRow lib x i r).toOption.toList else []
def projected (lib : Library) (x : Pair) (now : Row) (rows : List Row) :=
  (List.range rows.length).flatMap fun i => contribution lib x (stampAt now) i (rows.getD i [])

theorem snoc (lib x now rows r) :
    projected lib x now (rows ++ [r]) =
      projected lib x now rows ++ contribution lib x (stampAt now) rows.length r := by
  simp only [projected,List.length_append,List.length_cons,List.length_nil,List.range_succ,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have last : (rows ++ [r]).getD rows.length [] = r := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  rw [last]
  congr 1
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i m
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (List.mem_range.mp m)]

theorem date_match {s t env alt i} (eq : Aligned s t env alt i) (lib : Library) :
    eval lib s env dateGuard = .ok (.b (stampAt t.now == stampAt s.now)) := by
  obtain ⟨loop,lo,l⟩ := atIndex (eq.cols "loop" (by decide)) eq.typed (by decide) eq.index eq.old lib
  obtain ⟨day,da,d⟩ := atIndex (eq.cols "day" (by decide)) eq.typed (by decide) eq.index eq.old lib
  obtain ⟨phase,ph,p⟩ := atIndex (eq.cols "phase" (by decide)) eq.typed (by decide) eq.index eq.old lib
  obtain ⟨nl,cl⟩ := current eq.typed (k := "loop") (by decide)
  obtain ⟨nd,cd⟩ := current eq.typed (k := "day") (by decide)
  obtain ⟨np,cp⟩ := current eq.typed (k := "phase") (by decide)
  simp only [dateGuard,every,List.foldr,both,E.eq,E.b,f,eval.eq_1,eval.eq_3,eval.eq_5,eval.eq_6,
    l,d,p,readAt,cl,cd,cp,stampAt,lo,da,ph,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Binary.apply]
  by_cases leq : loop = nl <;> by_cases deq : day = nd <;> by_cases peq : phase = np <;>
    simp [leq,deq,peq]

def localEnv (env : Row) (i : Nat) (acc : V) : Row :=
  ("前缀号",.n i)::("累计.前缀号",acc)::env

structure Bound (s : Snapshot) (env : Row) (x : Pair) : Prop where
  reads : Readable program.schema 200 s
  cols : ∀ k ∈ sections, Column s env k
  vars : ∀ k ∈ usedVars, env.lookup k = [("候选项",encoded x)].lookup k

theorem Bound.localAt {s env x i r} (h : Bound s env x)
    (hit : s.past[i]? = some r) (acc : V) :
    Aligned s (plain r) (localEnv env i acc) (argsAt x i) i := by
  have distinct : ∀ k ∈ sections, "历史." ++ k ≠ "前缀号" ∧ "历史." ++ k ≠ "累计.前缀号" := by
    decide +kernel
  have disjoint : ∀ k ∈ usedVars, k ≠ "前缀号" ∧ k ≠ "累计.前缀号" := by decide +kernel
  refine ⟨h.reads,hit,?_,rfl,?_⟩
  · intro k m
    obtain ⟨t,xs,lookup,len,hits⟩ := h.cols k m
    refine ⟨t,xs,?_,len,hits⟩
    have d := distinct k m
    simp only [localEnv,List.lookup_cons,show ("历史." ++ k == "前缀号") = false by simp [d.1],
      show ("历史." ++ k == "累计.前缀号") = false by simp [d.2],lookup]
  · intro k m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · have d := disjoint k m
      simp only [localEnv,argsAt,List.lookup_cons,show (k == "前缀号") = false by simp [d.1],
        show (k == "累计.前缀号") = false by simp [d.2],h.vars k m]

theorem segment_value {s env x lib i out a} (h : Bound s env x)
    (idx : i < s.past.length)
    (ran : eval lib s (localEnv env i a) segment = .ok out) :
    ∃ t, out = .many .seq t (contribution lib x (stampAt s.now) i (s.past.getD i [])) := by
  have hit := h.localAt (List.getElem?_eq_getElem idx) a
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem idx]
  rw [segment,Death.eval_cond (date_match hit lib)] at ran
  change (if (stampAt s.past[i] == stampAt s.now) = true then _ else _) = _ at ran
  split at ran
  · rename_i eq
    rw [Flow.grantOne,E.one,eval.eq_4,← audited.2,at_old hit audited.1] at ran
    obtain ⟨val,row,ok⟩ := ok_bind ran
    change onRow lib x i s.past[i] = .ok val at row
    cases ok
    exact ⟨val.ty,by simp [contribution,eq,row,Except.toOption]⟩
  · rename_i ne
    rw [E.empty,eval.eq_1] at ran
    cases ran
    exact ⟨retryTableT,by simp [contribution,ne]⟩

def projectionAt (lib : Library) (s : Snapshot) (x : Pair) (i : Nat) :=
  contribution lib x (stampAt s.now) i (s.past.getD i [])

theorem reduce {s env x lib out} (bound : Bound s env x)
    (is : List Nat) (legal : ∀ i ∈ is, i < s.past.length)
    (zs : List V)
    (ran : (is.map V.n).foldlM (fun z i =>
      eval lib s (("前缀号",i)::("累计.前缀号",z)::env) ((acc "前缀号").cat segment))
      (.many .seq retryTableT zs) = .ok out) :
    out = .many .seq retryTableT (zs ++ is.flatMap (projectionAt lib s x)) := by
  induction is generalizing zs with
  | nil =>
    cases ran
    simp
  | cons i is ih =>
    rw [List.map_cons,List.foldlM_cons] at ran
    obtain ⟨v,step,next⟩ := ok_bind ran
    change eval lib s (localEnv env i (.many .seq retryTableT zs)) ((acc "前缀号").cat segment) =
      .ok v at step
    have prev : eval lib s (localEnv env i (.many .seq retryTableT zs)) (acc "前缀号") =
        .ok (.many .seq retryTableT zs) := by
      rw [acc,Casting.v,eval.eq_2]; rfl
    rw [E.cat,eval.eq_5,prev] at step
    obtain ⟨_,eq,step⟩ := ok_bind step
    cases eq
    obtain ⟨piece,h,last⟩ := ok_bind step
    obtain ⟨t,rfl⟩ := segment_value bound (legal i (List.mem_cons_self ..)) h
    change Except.ok (V.many .seq retryTableT (zs ++ projectionAt lib s x i)) = _ at last
    cases last
    rw [List.flatMap_cons,← List.append_assoc]
    exact ih (fun j m => legal j (List.mem_cons_of_mem _ m)) _ next

theorem body_value {s env x lib out} (bound : Bound s env x)
    (ran : eval lib s env body = .ok out) :
    out = .many .seq retryTableT (projected lib x s.now s.past) := by
  obtain ⟨t,xs,lookup,len,_⟩ := bound.cols "loop" (by decide)
  have idx : eval lib s env indices =
      .ok (.many .seq .nat ((List.range s.past.length).map V.n)) := by
    rw [indices,E.size,eval.eq_4,eval.eq_4,v,eval.eq_2,show "历史.loop" = "历史." ++ "loop" by rfl,lookup]
    rw [← len]; rfl
  rw [body,flat,eval.eq_8,idx,E.empty,eval.eq_1] at ran
  exact reduce (lib := lib) bound (List.range s.past.length) (fun _ m => List.mem_range.mp m) [] ran

theorem witness_history {s x param r} (reads : Readable program.schema 200 s)
    (real : Witness s x param r) :
    r.h.map (Retry.row candidateT) = projected menuLib x s.now s.past := by
  obtain ⟨env,ran,cols,keep⟩ := column_set (ks := sections) (real.past [])
  have vars : ∀ k ∈ usedVars, env.lookup k = [("候选项",encoded x)].lookup k := by
    have safe : ∀ k ∈ usedVars, k ∉ sections.map ("历史." ++ ·) ∧
        k ≠ "累计.候选项" ∧ k ≠ "查询" := by decide +kernel
    intro k m
    obtain ⟨disjoint,a,b⟩ := safe k m
    rw [keep _ disjoint]
    simp only [itemValues,List.lookup_cons,show (k == "累计.候选项") = false by simp [a],
      show (k == "查询") = false by simp [b],List.lookup_nil]
  exact (V.many.inj (body_value ⟨reads,cols,vars⟩ ran)).2.2

end Rule.Friendly.Evidence.Log
