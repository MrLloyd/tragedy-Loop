import Protagonist.Equivalence
import Protagonist.FrontierProof

/-! 游标之前的旧页不能直接算成本版命中。任意晚的原串访问仍能补齐每个有限证人。 -/
namespace Joint.Session
open Lean Rule Machine

def Stored (ds : List (String × Frontier.Deck)) : Prop :=
  ∀ w j root, Json.parse w = .ok j → Flow.beginGame Round.program Round.extra j = .ok root →
    Frontier.Good j root (startDeck ds w root)

structure Covered (s : Session) : Prop where
  ready : s.reason = none
  sound : ∀ x ∈ s.saved, ValidHit s.plan.q x
  store : Stored s.table.decks
  past : ∀ i, s.since ≤ 3*i+2 → i < s.turn / 3 →
    ∀ xs, universal s.plan.q (diagonal i) = .ok xs → xs ⊆ s.saved

theorem start_covered {q v prior s} (ok : start q v prior = .ok s) :
    s.Covered ∧ s.plan.q = q ∧ s.version = v ∧ s.saved = [] ∧ s.turn = 0 := by
  cases p : prepare q.rankedSeed with
  | error _ => simp [start,makePlan,p,Bind.bind,Except.bind] at ok
  | ok plans =>
    simp only [start,makePlan,p,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
    subst s
    exact ⟨⟨rfl,by simp,fun _ _ _ _ init => Frontier.seed_good init,by simp⟩,rfl,rfl,rfl,rfl⟩

theorem append_covered {s t u : Session} (prev : Stored s.table.decks)
    (ready : t.reason = none) (fresh : t.saved = [])
    (ok : s.resume t = .ok u) :
    u.Covered ∧ u.turn = s.turn ∧ u.plan = t.plan ∧ u.anchors =
      (s.version,s.plan.q.target) :: s.anchors := by
  unfold resume at ok
  split at ok
  · cases ok
    refine ⟨⟨ready,?_,prev,?_⟩,rfl,rfl,rfl⟩
    · simp [inheritFrom,fresh]
    · simp only [inheritFrom]; intro i hi lt; omega
  · contradiction

theorem record_covered {s : Session} (base : s.Covered) (q : Query) :
    Covered {s with recorded := some q} :=
  ⟨base.ready,base.sound,base.store,base.past⟩

theorem pending_iff {s : Session} (base : s.Covered) (x : Hit) :
    (x ∈ s.saved ∨ ∃ i ≥ s.turn / 3, ∃ xs, universal s.plan.q (diagonal i) = .ok xs ∧ x ∈ xs) ↔
      ValidHit s.plan.q x := by
  rw [late_iff]
  exact or_iff_right_of_imp (base.sound x)

private theorem skip {ds : List (String × Frontier.Deck)} {v w : String} (ne : v ≠ w) :
    (saveDeck ds w a).lookup v = ds.lookup v := by
  have off : (v == w) = false := by simp [ne]
  have e : (ds.filter (fun x => x.1 != w)).lookup v = ds.lookup v := by
    induction ds with
    | nil => rfl
    | cons pair tail ih =>
      obtain ⟨k,d⟩ := pair
      by_cases eq : k = w
      · subst k; simp [List.lookup,off,ih]
      · simp [List.lookup,eq,ih]
  simp [saveDeck,List.lookup,off,e]

theorem Stored.save {ds w j root a} (old : Stored ds)
    (parse : Json.parse w = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (ok : Frontier.Good j root a) : Stored (saveDeck ds w a) := by
  intro v c r p i
  by_cases eq : v = w
  · subst v
    rw [parse] at p
    cases p
    rw [init] at i
    cases i
    simpa [startDeck,saveDeck,List.lookup] using ok
  · unfold startDeck
    rw [skip eq]
    exact old v c r p i

/-- 完整访问包含同串相应原始深度格的全部相容停点。 -/
def Required (s : Session) (k : Ticket) (xs : List Hit) :=
  k.fast = false → ∀ ys, examine false s.plan.q k.w k.depth = .ok ys → ys ⊆ xs

theorem visit_ok (s : Session) (base : s.Covered) (k : Ticket) :
    ∃ xs tab, s.visit k = .ok (s.accept xs tab) ∧ Stored tab.decks ∧
      (∀ x ∈ xs, ValidHit s.plan.q x) ∧ Required s k xs := by
  simp only [visit,Init.fetch_eq,Required,examine]
  cases p : Json.parse k.w with
  | error _ => exact ⟨[],_,rfl,base.store,by simp,by simp⟩
  | ok j =>
    obtain ⟨o,ini⟩ := begin_total s.plan.q j
    cases o with
    | none =>
      simp only [Except.map,ini]
      exact ⟨[],_,rfl,base.store,by simp,by simp⟩
    | some root =>
      have init := start_iff.mp ini
      have g := base.store k.w j root p init.1
      have after := g.pump_good k.fast s.plan.q.target k.depth
      simp only [Except.map,ini,(Frontier.runPump _ _ _ _ _ _ _).property.1,after.total,
        Bool.false_eq_true,if_false]
      refine ⟨_,_,rfl,base.store.save p init.1 after,?_,?_⟩
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        obtain ⟨mem,view⟩ := List.mem_filter.mp hu
        exact ⟨p,root,init,after.sound u mem,view⟩
      · intro slow ys ok x hx
        unfold checked at ok
        split at ok
        · contradiction
        cases ok
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        have wf := forest_sound hu
        exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨by rw [slow]; exact g.complete wf,
          by obtain ⟨_,_,_,view⟩ := wf; exact view⟩,rfl⟩

theorem batch_ok (s : Session) (base : s.Covered) :
    ∃ xs tab, s.one = .ok (s.accept xs tab) ∧ Stored tab.decks ∧
      (∀ x ∈ xs, ValidHit s.plan.q x) ∧
      (∀ k, s.pick = some k → Required s k xs) := by
  unfold one
  cases pick : s.pick with
  | none => exact ⟨[],_,rfl,base.store,by simp,by simp⟩
  | some k =>
    obtain ⟨xs,tab,run,st,valid,all⟩ := visit_ok s base k
    exact ⟨xs,tab,run,st,valid,by simpa using all⟩

private theorem accept_covered {s : Session} {xs : List Hit} {tab : s.plan.Table s.version}
    (base : s.Covered) (st : Stored tab.decks) (valid : ∀ x ∈ xs, ValidHit s.plan.q x)
    (all : ∀ k, s.pick = some k → Required s k xs) :
    Covered (s.accept xs tab) := by
  refine ⟨base.ready,?_,st,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact valid x (List.mem_reverse.mp h)
    · exact base.sound x h
  · intro i since hi ys hy x hx
    apply List.mem_append.mpr
    by_cases old : i < s.turn / 3
    · exact .inr (base.past i since old ys hy hx)
    simp only [accept] at hi
    split at hi
    · rename_i empty
      have nil : s.prior = [] := by simpa using empty
      have rem : s.turn % 3 = 2 := by omega
      have index : s.turn / 3 = i := by omega
      have a := all _ (by simp only [pick,nil,rem,beq_self_eq_true,if_true,address,index]; rfl)
      exact .inl (List.mem_reverse.mpr (a rfl ys hy hx))
    · contradiction

private theorem accept_clock (s : Session) (xs : List Hit) (tab : s.plan.Table s.version) :
    s.turn + 1 + (s.accept xs tab).prior.length = (s.accept xs tab).turn + s.prior.length := by
  cases h : s.prior <;> simp [accept,h] <;> omega

/-- 额度为零只用作归纳基。等式同时跟踪未消耗的旧命中与新格序号。 -/
theorem advance_ok {s : Session} (base : s.Covered) (n : Nat) :
    ∃ t, s.advance n = .ok t ∧ t.Covered ∧ t.plan = s.plan ∧ t.version = s.version ∧
      s.turn + n + t.prior.length = t.turn + s.prior.length ∧ t.since = s.since ∧ ∃ delta, t.saved = delta ++ s.saved := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,base,rfl,rfl,rfl,rfl,[],rfl⟩
  | succ n ih =>
    obtain ⟨xs,tab,res,store,valid,all⟩ := batch_ok s base
    obtain ⟨t,run,covered,plan,version,count,since,delta,more⟩ := ih (accept_covered base store valid all)
    refine ⟨t,?_,covered,plan,version,?_,since,delta ++ xs.reverse,?_⟩
    · simp only [advance,res,Except.bind,run]
    · change (s.accept xs tab).turn + n + t.prior.length = t.turn + (s.accept xs tab).prior.length at count
      have := accept_clock s xs tab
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
      s.turn + n + t.prior.length = t.turn + s.prior.length ∧ t.since = s.since ∧ ∃ delta, t.saved = delta ++ s.saved := by
  obtain ⟨u,steps,post⟩ := advance_ok base n
  rw [← run_steps base.ready,res] at steps
  have eq : t = u := Except.ok.inj steps
  exact eq.symm ▸ post

theorem page_eventually {s : Session} (base : s.Covered) (i n : Nat)
    (late : s.since ≤ 3*i+2) (enough : s.prior.length + 3*(i+1) ≤ n) :
    ∃ t reply, s.run n = .ok (t,reply) ∧ t.Covered ∧ t.plan = s.plan ∧
      i < t.turn / 3 ∧ ∀ xs, universal s.plan.q (diagonal i) = .ok xs → xs ⊆ t.saved := by
  obtain ⟨t,steps,covered,plan,_,clock,since,_⟩ := advance_ok base n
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
    exact covered.past i (since.symm ▸ late) done

/-- 从某个正的有限累计额度起，任意更大的额度均保留这个见证。 -/
theorem eventual_hit {s : Session} (base : s.Covered) {x : Hit} (valid : ValidHit s.plan.q x) :
    ∃ bound, 0 < bound ∧ ∀ n ≥ bound, ∃ t reply, s.run n = .ok (t,reply) ∧ x ∈ t.saved := by
  obtain ⟨i,lo,xs,hit,mem⟩ := (late_iff _ _ s.since).mpr valid
  refine ⟨s.prior.length + 3*(i+1),by omega,?_⟩
  intro n enough
  obtain ⟨t,reply,res,_,_,_,kept⟩ := page_eventually base i n (by omega) enough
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
