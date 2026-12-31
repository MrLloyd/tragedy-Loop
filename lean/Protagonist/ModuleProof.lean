import Protagonist.ModuleSupport

/-! 公开提取、联立表与 G3 扣护。前两个定理定位任意长通告列中的读点与边界，
    授权等式把提取的输入还原到原始执行列。行见证在所有读点共用一个坐标赋值。 -/

namespace Joint.ModuleSupport
open Support

theorem records_iff (s : Panel) (i : Nat) (xs : List Msg) (r : Read) :
    r ∈ records s i xs ↔
      ∃ pre m tail, xs = pre ++ m :: tail ∧
        r = ⟨i+pre.length,pre.foldl Panel.step s,m,(pre.foldl Panel.step s).step m⟩ := by
  induction xs generalizing s i with
  | nil => simp [records]
  | cons m xs ih =>
    rw [records,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨pre,u,tail,rfl,rfl⟩)
      · exact ⟨[],m,xs,rfl,rfl⟩
      · exact ⟨m::pre,u,tail,rfl,by simp; omega⟩
    · rintro ⟨pre,u,tail,h,rfl⟩
      cases pre with
      | nil =>
        cases h
        exact Or.inl rfl
      | cons y pre =>
        cases h
        exact Or.inr ⟨pre,u,tail,rfl,by simp; omega⟩

theorem sections_iff (test : Read → Bool) (xs : List Read) (z : Section) :
    z ∈ sections test xs ↔
      ∃ pre r tail, xs = pre ++ r :: tail ∧ test r = true ∧
        z = ⟨r,tail.takeWhile (!·.changed),tail.find? Read.changed⟩ := by
  induction xs with
  | nil => simp [sections]
  | cons r xs ih =>
    have step : z ∈ sections test (r::xs) ↔
        (test r = true ∧ z = ⟨r,xs.takeWhile (!·.changed),xs.find? Read.changed⟩) ∨
        z ∈ sections test xs := by cases e : test r <;> simp [sections,e]
    rw [step,ih]
    constructor
    · rintro (⟨t,h⟩|⟨pre,u,tail,rfl,t,h⟩)
      · exact ⟨[],r,xs,rfl,t,h⟩
      · exact ⟨r::pre,u,tail,rfl,t,h⟩
    · rintro ⟨pre,u,tail,h,t,d⟩
      cases pre with
      | nil =>
        cases h
        exact Or.inl ⟨t,d⟩
      | cons y pre =>
        cases h
        exact Or.inr ⟨pre,u,tail,rfl,t,d⟩

def observed (s : Rule.Machine.State) (q : Query) (v : View) : Context :=
  let c := extract q.header (if q.header.m == "FS" then [] else visible s v.seat)
  {c with letters := q.target.flatMap fun u => bySeat u.seat (visible s u.seat)}

theorem prepare_of_exact {s : Rule.Machine.State} {q : Query} {v : View} {vs : List View}
    (cols : q.target = v :: vs) (hit : exactView q.target s = true) :
    prepare q = observed s q v := by
  have each : ∀ t ∈ q.target, visible s t.seat = t.msgs := by
    intro t mem
    have m : t ∈ q.target.zipIdx.map Prod.fst := by simpa using mem
    obtain ⟨⟨u,i⟩,hi,eq⟩ := List.mem_map.mp m
    change u = t at eq
    subst u
    unfold exactView at hit
    exact (of_decide_eq_true (List.all_eq_true.mp hit (t,i) hi)).1
  have letters : (q.target.flatMap fun u => bySeat u.seat (visible s u.seat)) =
      q.target.flatMap fun u => bySeat u.seat u.msgs := by
    simp only [List.flatMap_def]
    congr 1
    exact List.map_congr_left (fun t ht => congrArg (bySeat t.seat) (each t ht))
  have head := each v (by simp [cols])
  unfold observed
  simp only [letters,head]
  simp only [prepare,cols]

theorem guard_iff (reason : String) (ok : Bool) (row : Domain) :
    row ∈ (guardRow reason ok).table.rows ↔ row = [("守卫","1")] ∧ ok = true := by
  simp [guardRow,Factor.row_iff,Factor.guard,Box,atoms]

theorem pair_alias_iff (reason : String) (a b : Axis) (eq : a.1 = b.1)
    (ok : String → String → Bool) (i : String) :
    [(a.1,i)] ∈ (pairRow reason a b ok).table.rows ↔
      i ∈ a.2 ∧ i ∈ b.2 ∧ ok i i = true := by
  rw [pairRow,dif_pos eq,Factor.unary_iff]
  simp

theorem pair_iff (reason : String) (a b : Axis) (ne : a.1 ≠ b.1)
    (ok : String → String → Bool) (i j : String) :
    [(a.1,i),(b.1,j)] ∈ (pairRow reason a b ok).table.rows ↔
      i ∈ a.2 ∧ j ∈ b.2 ∧ ok i j = true := by
  rw [pairRow,dif_neg ne,Factor.binary_iff]

def Witness (fs : List Factor) : Prop :=
  ∃ v, Network.Single v ∧ v ⊆ (seed fs).domain ∧
    ∀ f ∈ fs, ∃ row, Box f.axes row ∧ f.accept row = true ∧ row ⊆ v

theorem joint_iff (fs : List Factor) : joint fs = true ↔ Witness fs := by
  simp [joint,Network.support_iff,Witness,Network.Satisfies,Factor.row_iff,and_assoc]

theorem Context.keep_iff (c : Context) (y : String) (x names : List String)
    (assigned : Assigned) (days : Option Make.Calendar) (extras : Option Lean.Json)
    (loaded : Option Structure) :
    c.keep y x names assigned days extras loaded = true ↔
      c.header.m = "FS" ∨ c.empty = true ∨
      candidatePlans c.header.m y x extras loaded = none ∨
      ∃ ps, candidatePlans c.header.m y x extras loaded = some ps ∧
        ∃ p ∈ scopes c.header.m ps names assigned days extras, Witness (c.factors p) := by
  cases e : candidatePlans c.header.m y x extras loaded <;>
    simp [Context.keep,e,List.any_eq_true,joint_iff,or_assoc]

/-- 未读附参、日历或后缀槽时不要求它们唯一。只要原始分支投影有共同见证，
    被选中的同一制作就不会因本次局部联立而失去支持。 -/
theorem keeps_observed {s : Rule.Machine.State} {q : Query} {v : View} {vs : List View}
    (cols : q.target = v :: vs) (hit : exactView q.target s = true)
    {plan : Structure} {p : Scope} {names assigned days extras}
    (address : p ∈ scopes q.header.m [plan] names assigned days extras)
    (good : Witness ((observed s q v).factors p)) :
    (prepare q).keep plan.y plan.x names assigned days extras (some plan) = true := by
  rw [prepare_of_exact cols hit,Context.keep_iff]
  exact Or.inr (Or.inr (Or.inr ⟨[plan],rfl,p,address,good⟩))

open Rule

theorem mitigate_eval (lib : Library) (s : Snapshot) (immune : Bool) (g n : Nat) :
    eval lib s [("伤害",.pair (.b immune) (.pair (.n g) (.n n)))] Death.mitigate.body =
      .ok (.pair (.n (mitigated immune g n).1) (.n (mitigated immune g n).2)) := by
  cases immune <;>
    simp only [Death.mitigate,mitigated,E.first,E.second,E.n,E.pair,eval.eq_1,eval.eq_2,
      eval.eq_4,eval.eq_5,eval.eq_6,eval.eq_7,need,List.lookup_cons,beq_self_eq_true,↓reduceIte,
      Bool.false_eq_true,Bind.bind,Except.bind,Except.pure,Pure.pure,Binary.apply,Unary.apply,
      show ("计" == "伤害") = false from rfl,show ("伤害" == "计") = false from rfl]

theorem mitigated_eq (immune : Bool) (g n : Nat) :
    mitigated immune g n =
      if immune then (0,0) else (min g n,n - g) := by
  cases immune <;> simp [mitigated] <;> omega

theorem debit_immune (r : Read) (a : String) (n : Nat) :
    debitMatches r a true n = true ↔
      r.post.count a "护" = r.prior.count a "护" ∧ a ∉ r.post.dead := by
  by_cases h : a = "从者"
  · simp [debitMatches,h,mitigated_eq,and_comm]
  · simp [debitMatches,h,mitigated_eq]

theorem debit_direct (r : Read) (a : String) (n : Nat) (ne : a ≠ "从者")
    (alone : r.prior.live "从者" = false) :
    debitMatches r a false n = true ↔
      r.post.count a "护" = r.prior.count a "护" - n ∧
      (a ∈ r.post.dead ↔ r.prior.count a "护" < n) := by
  by_cases h : a ∈ r.post.dead <;> simp [debitMatches,ne,alone,mitigated_eq,h] <;> omega

theorem one_guard (r : Read) (a : String) (immune : Bool)
    (ne : a ≠ "从者") (alone : r.prior.live "从者" = false)
    (alive : a ∉ r.post.dead) (stock : r.prior.count a "护" = 1) :
    debitMatches r a immune 1 = true ↔ r.post.count a "护" = if immune then 1 else 0 := by
  cases immune <;> simp [debit_immune,debit_direct r a 1 ne alone,alive,stock]

theorem deathKey_low {p : Scope} {s : Panel} (role : String)
    (wm : "WM.R10" ∉ p.plan.x) (low : s.areaPlot p.plan.y "都市" < 2) :
    deathKey p s role = true ↔ role = "关键人物" := by
  simp [deathKey,wm,Nat.not_le.mpr low]

end Joint.ModuleSupport
