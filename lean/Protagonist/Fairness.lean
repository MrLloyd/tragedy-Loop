import Protagonist.Equivalence

/-! 从真实会话的有限额度出发。旧命中消耗一次工作后出队，
每三个新地址包含一格通用展开。已见与未决部分在每个边界共同覆盖原定义。 -/
namespace Joint.Session
open Lean

/-- 只对继续搜索的会话使用。全域反证由受理分支独立处理。 -/
structure Covered (s : Session) : Prop where
  ready : s.reason = none
  sound : ∀ x ∈ s.saved, ValidHit s.plan.q x
  prior : ∀ x ∈ s.prior, Anchored s.plan.q x
  past : ∀ i, i < s.turn / 3 → ∀ xs, universal s.plan.q (diagonal i) = .ok xs → xs ⊆ s.saved

theorem start_covered {q v prior s} (old : ∀ x ∈ prior, Anchored q x)
    (ok : start q v prior = .ok s) :
    s.Covered ∧ s.plan.q = q ∧ s.version = v ∧ s.saved = [] ∧ s.turn = 0 ∧ s.prior = prior := by
  cases p : prepare q.rankedSeed with
  | error _ => simp [start,makePlan,p,Bind.bind,Except.bind] at ok
  | ok plans =>
    simp only [start,makePlan,p,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
    subst s
    exact ⟨⟨rfl,by simp,old,by simp⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem append_covered {q v prev s} (before : Covered prev)
    (ext : q.extendsOld prev.plan.q = true) (ok : start q v prev.saved = .ok s) :
    s.Covered ∧ s.plan.q = q ∧ s.version = v ∧ s.saved = [] ∧ s.turn = 0 ∧ s.prior = prev.saved :=
  start_covered (fun x hx => transfer ext (before.sound x hx).anchor) ok

theorem record_covered {s : Session} (base : s.Covered) (q : Query) :
    Covered {s with recorded := some q} :=
  ⟨base.ready,base.sound,base.prior,base.past⟩

/-- 已验证的历史加上尚未处理的通用地址的真实匹配，逐历史等于原始可达集。 -/
theorem pending_iff {s : Session} (base : s.Covered) (x : Hit) :
    (x ∈ s.saved ∨ ∃ i ≥ s.turn / 3, ∃ xs, universal s.plan.q (diagonal i) = .ok xs ∧ x ∈ xs) ↔
      ValidHit s.plan.q x := by
  constructor
  · rintro (mem | ⟨i,_,xs,hit,mem⟩)
    · exact base.sound x mem
    · exact (universal_iff ..).mp ⟨i,xs,hit,mem⟩
  · intro valid
    obtain ⟨i,xs,hit,mem⟩ := (universal_iff ..).mpr valid
    by_cases h : i < s.turn / 3
    · exact .inl (base.past i h xs hit mem)
    · exact .inr ⟨i,Nat.le_of_not_gt h,xs,hit,mem⟩

private theorem accept_covered {s : Session} {xs : List Hit} (base : s.Covered)
    (result : s.batch = .ok xs) (valid : ∀ x ∈ xs, ValidHit s.plan.q x) :
    Covered {s.accept xs with table := s.workItem.2} := by
  refine ⟨base.ready,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact valid x (List.mem_reverse.mp h)
    · exact base.sound x h
  · exact fun x hx => base.prior x (List.mem_of_mem_drop hx)
  · intro i hi ys hy x hx
    apply List.mem_append.mpr
    by_cases old : i < s.turn / 3
    · exact .inr (base.past i old ys hy hx)
    · simp only [accept] at hi
      split at hi
      · rename_i empty
        have nil : s.prior = [] := by simpa using empty
        have rem : s.turn % 3 = 2 := by omega
        have index : s.turn / 3 = i := by omega
        change universal s.plan.q (diagonal i) = .ok ys at hy
        simp only [batch,nil,page,beq_iff_eq,rem,if_true,address,index,hy] at result
        cases result
        exact .inl (List.mem_reverse.mpr hx)
      · contradiction

private theorem accept_clock (s : Session) (xs : List Hit) :
    s.turn + 1 + (s.accept xs).prior.length = (s.accept xs).turn + s.prior.length := by
  cases h : s.prior <;> simp [accept,h] <;> omega

/-- 额度为零只用作归纳基。等式同时跟踪未消耗的旧命中与新格序号。 -/
theorem advance_ok {s : Session} (base : s.Covered) (n : Nat) :
    ∃ t, s.advance n = .ok t ∧ t.Covered ∧ t.plan = s.plan ∧ t.version = s.version ∧
      s.turn + n + t.prior.length = t.turn + s.prior.length ∧ ∃ delta, t.saved = delta ++ s.saved := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,base,rfl,rfl,rfl,[],rfl⟩
  | succ n ih =>
    obtain ⟨xs,res,valid⟩ := batch_ok s base.prior
    obtain ⟨t,run,covered,plan,version,count,delta,more⟩ := ih (accept_covered base res valid)
    refine ⟨t,?_,covered,plan,version,?_,delta ++ xs.reverse,?_⟩
    · simp only [advance,one_eq,res,Except.map,Except.bind,run]
    · change (s.accept xs).turn + n + t.prior.length = t.turn + (s.accept xs).prior.length at count
      have := accept_clock s xs
      omega
    · rw [more,List.append_assoc]
      rfl

/-- 任意分片先执行 m 再执行 n，与一次执行相同总量一致。 -/
theorem advance_add (s : Session) (m n : Nat) :
    s.advance (m+n) = (s.advance m).bind (fun t => t.advance n) := by
  induction m generalizing s with
  | zero => simp [advance,Except.bind]
  | succ m ih =>
    rw [Nat.succ_add,advance,advance]
    cases one : s.one <;> simp [Except.bind,ih]

theorem run_steps {s : Session} (ready : s.reason = none) (n : Nat) :
    (s.run n).map Prod.fst = s.advance n := by
  cases result : s.advance n <;>
    simp [run,ready,result,Bind.bind,Except.bind,Except.map,pure,Except.pure]

theorem run_covered {s t : Session} {n reply} (base : s.Covered)
    (res : s.run n = .ok (t,reply)) :
    t.Covered ∧ t.plan = s.plan ∧ t.version = s.version ∧
      s.turn + n + t.prior.length = t.turn + s.prior.length ∧ ∃ delta, t.saved = delta ++ s.saved := by
  obtain ⟨u,steps,post⟩ := advance_ok base n
  rw [← run_steps base.ready,res] at steps
  have eq : t = u := Except.ok.inj steps
  exact eq.symm ▸ post

theorem page_eventually {s : Session} (base : s.Covered) (i n : Nat)
    (enough : s.prior.length + 3*(i+1) ≤ n) :
    ∃ t reply, s.run n = .ok (t,reply) ∧ t.Covered ∧ t.plan = s.plan ∧
      i < t.turn / 3 ∧ ∀ xs, universal s.plan.q (diagonal i) = .ok xs → xs ⊆ t.saved := by
  obtain ⟨t,steps,covered,plan,_,clock,_⟩ := advance_ok base n
  have done : i < t.turn / 3 := by omega
  rw [← run_steps base.ready] at steps
  cases result : s.run n with
  | error e => simp [result,Except.map] at steps
  | ok pair =>
    obtain ⟨u,reply⟩ := pair
    simp [result,Except.map] at steps
    subst u
    refine ⟨_,reply,rfl,covered,plan,done,?_⟩
    rw [← plan]
    exact covered.past i done

/-- 从某个正的有限累计额度起，任意更大的额度均保留这个见证。 -/
theorem eventual_hit {s : Session} (base : s.Covered) {x : Hit} (valid : ValidHit s.plan.q x) :
    ∃ bound, 0 < bound ∧ ∀ n ≥ bound, ∃ t reply, s.run n = .ok (t,reply) ∧ x ∈ t.saved := by
  obtain ⟨i,xs,hit,mem⟩ := (universal_iff ..).mpr valid
  refine ⟨s.prior.length + 3*(i+1),by omega,?_⟩
  intro n enough
  obtain ⟨t,reply,res,_,_,_,kept⟩ := page_eventually base i n enough
  exact ⟨t,reply,res,kept xs hit mem⟩

theorem history_union_iff {s : Session} (base : s.Covered) (x : Hit) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧ x ∈ t.saved) ↔ ValidHit s.plan.q x := by
  constructor
  · rintro ⟨n,t,reply,res,hx⟩
    obtain ⟨covered,plan,_⟩ := run_covered base res
    rw [← plan]
    exact covered.sound x hx
  · intro valid
    obtain ⟨n,_,all⟩ := eventual_hit base valid
    exact ⟨n,all n (Nat.le_refl n)⟩

private theorem erase_mem (k : String) (xs seen : List String) :
    k ∈ List.eraseDups.loop xs seen ↔ k ∈ xs ∨ k ∈ seen := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons head tail ih =>
    rw [List.eraseDups.loop]
    split
    · rename_i found
      have mem := List.elem_iff.mp found
      rw [ih,List.mem_cons]
      by_cases h : k = head
      · simp [h,mem]
      · simp [h]
    · simp only [ih,List.mem_cons]
      rw [or_left_comm,or_assoc]

theorem mem_keys (s : Session) (k : String) :
    k ∈ s.keys ↔ ∃ x ∈ s.saved, x.key = k := by
  simp [keys,List.eraseDups,erase_mem,List.mem_map]

theorem key_union_iff {s : Session} (base : s.Covered) (k : String) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧ k ∈ t.keys) ↔ Original s.plan.q k := by
  constructor
  · rintro ⟨n,t,reply,res,hk⟩
    obtain ⟨x,hx,rfl⟩ := (mem_keys t k).mp hk
    obtain ⟨parsed,root,init,path,view⟩ := (history_union_iff base x).mp ⟨n,t,reply,res,hx⟩
    exact ⟨x.writing,x.candidate,root,x.state,parsed,init,path,view,rfl⟩
  · rintro ⟨w,j,root,t,parsed,init,path,view,rfl⟩
    let x : Hit := ⟨w,j,t⟩
    obtain ⟨n,u,reply,res,hx⟩ :=
      (history_union_iff base x).mpr ⟨parsed,root,init,path,view⟩
    exact ⟨n,u,reply,res,(mem_keys _ _).mpr ⟨x,hx,rfl⟩⟩

end Joint.Session
