import Protagonist.ModuleWitness

/-! 本文件直接对读入的规则数据、求值器和模块表断言。
    公式求值不要求特定牌局、循环次数、保护数或事件袋大小。 -/
namespace Joint.ModuleSupport
open Rule Support

theorem danger_eval (lib : Library) (s : Snapshot) (soldier : Bool) (requests : Nat) :
    eval lib s [("判断",.pair (.b soldier) (.n requests))] Death.danger.body =
      .ok (.b (!soldier && 0 < requests)) := by
  simp only [Death.danger,E.first,E.second,E.n,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
    List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,Binary.apply,Unary.apply,
    Pure.pure,Except.pure]

def levelRows (plots serial : Nat) (requests : List V) :=
  (if 1 ≤ plots then requests else []) ++
    (if 2 ≤ plots then [V.pair (.n serial) (.null Neighborhood.card)] else [])

theorem level_eval (lib : Library) (s : Snapshot) (plots serial : Nat) (requests : List V) :
    eval lib s [("分层",.pair (.n plots) (.pair (.n serial) (.many .seq Death.requestTy requests)))]
      Death.level.body = .ok (.pack .bag Death.requestTy (levelRows plots serial requests)) := by
  by_cases one : 1 ≤ plots <;> by_cases two : 2 ≤ plots <;>
    simp only [levelRows,Death.level,E.first,E.second,E.empty,E.one,E.pair,E.cat,E.n,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,beq_self_eq_true,
      need,Bind.bind,Except.bind,Binary.apply,Unary.apply,Pure.pure,Except.pure,
      one,two,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem hospital_guard (p : Scope) (r : Read) (t : Item) (z a role : String)
    (hospital : t.area? = some z) (here : r.prior.zone a = z)
    (simple : t.actor ≠ "临时工") (normal : a ≠ "仙人") (twin : role ≠ "双胞胎")
    (ne : a ≠ "从者") (alone : r.prior.live "从者" = false)
    (alive : a ∉ r.post.dead) (stock : r.prior.count a "护" = 1) :
    areaRead p r t a role = true ↔
      r.post.count a "护" = if p.immune r.prior a role then 1 else 0 := by
  simp [areaRead,hospital,here,simple,normal,twin,one_guard r a _ ne alone alive stock]

theorem target_after_copy (p : Scope) (a : String) (physical : a ≠ "临时工？")
    (different : a ≠ "模仿犯") (copy : p.copy = some a)
    (anniversary : p.m = "BTX+") (cover : p.target = some "模仿犯") (r : Slot) :
    p.axis "模仿犯" = p.axis a ∧ p.initial a r = r ∧
      p.initial "模仿犯" r = ⟨"因果残片",none,[]⟩ := by
  simp [Scope.axis,Scope.options,Scope.origin,Scope.initial,copy,anniversary,cover,physical,
    different,Ne.symm different]

theorem wm_extra (p : Scope) (e : Section) (t : Item) (hm : p.m = "WM") :
    heroSource p e t = true := by simp [heroSource,hm]

theorem mz_actual (p : Scope) (e : Section) (t : Item)
    (hm : p.m = "MZ") (seen : e.has "主人公死亡" = true) (k : t.key = "MZ.E8") :
    opening p e t = false := by
  have h : t.area? = none := by simp only [Item.area?,k]; rfl
  have no : heroSource p e t = false := by
    simp only [heroSource,seen,hm,h,k]
    split
    · contradiction
    · split <;> rfl
  simp [opening,no]

theorem crowd_iff (s : Panel) (t : Item) (minimum : Nat)
    (defineMin : minimum = if t.key = "HSA.E7" then 0 else if t.key = "HSA.E9" then 1 else 2) :
    s.crowd t = true ↔
      minimum ≤ s.dead.countP (s.zone · == t.actor) + s.count t.actor "密" := by
  simp [Panel.crowd,defineMin]

theorem tiger (p : Scope) (s : Panel) (a : String)
    (hm : p.m = "HSA") (uneasy : 2 ≤ s.uneasy a) :
    p.immune s a "纸老虎" = false := by simp [Scope.immune,hm,uneasy]

theorem lower_upper (p : Scope) (s : Panel) (a r : String) (base : Slot)
    (present : base ∈ p.options a) :
    (p.certain s a r = true → p.current s a base = r) ∧
    (p.current s a base = r → p.possible s a r = true) := by
  exact ⟨fun h => beq_iff_eq.mp (List.all_eq_true.mp h _ present),
    fun h => List.any_eq_true.mpr ⟨base,present,beq_iff_eq.mpr h⟩⟩

private theorem any_iff {α : Type} (f : α → Bool) (x : Option α) :
    x.any f = true ↔ ∃ u, x = some u ∧ f u = true := by cases x <;> simp

theorem foolCleared {ρ : Value} {p : Scope} {e : Section} {ts : List Item} {r : Read}
    {a : String} {n : Nat} (mc : p.m = "MC") (atStage : r ∈ e.body)
    (old : ((a,"不安"),n) ∈ r.prior.counters) (less : r.post.count a "不安" < n)
    (each : ∀ f ∈ foolRows p e ts, Allows ρ f) :
    e.announced = true ∧ r.post.count a "不安" = 0 ∧
      (∃ t, readItem ts (ρ (dayAxis e.date ts).1) = some t ∧ a ∈ t.names) ∧
      ∃ x, p.read a (ρ (p.axis a).1) = some x ∧ p.current r.prior a x = "愚者" := by
  simp only [foolRows,mc,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at each
  have hit := each _ (List.mem_flatMap.mpr ⟨r,atStage,List.mem_map.mpr
    ⟨a,by exact List.mem_filterMap.mpr ⟨((a,"不安"),n),old,by simp [less]⟩,rfl⟩⟩)
  have yes := (pair_allows _ _ _ _ _).mp hit
  simp only [any_iff,Bool.and_eq_true,List.contains_iff,beq_iff_eq] at yes
  obtain ⟨_,_,t,ti,⟨⟨ann,mem⟩,zero⟩,slot⟩ := yes
  exact ⟨ann,zero,⟨t,ti,mem⟩,slot⟩

theorem ahr_final (c : Context) (p : Scope) (b : Section)
    (clean : "MZ.R8" ∉ p.plan.x) (plain : "MC.R10" ∉ p.plan.x) :
    publicLoss c p b "AHR.R4" = true ↔ b.start.post.meter % 2 = 0 := by
  simp [publicLoss,clean,plain]

theorem ll_c (ρ : Value) (c : Context) (p : Scope) (r : Read)
    (ll : p.m = "LL") (before : r.prior.phase = "轮末") (after : r.post.phase = "C推理")
    (ok : ∀ f ∈ LLrows c p r, Allows ρ f) : "LL.R8" ∈ p.plan.x := by
  simp only [LLrows,ll,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,before,after,
    beq_self_eq_true,Bool.and_self] at ok
  exact List.contains_iff.mp ((guard_allows _ _ _).mp (ok _ List.mem_cons_self)).2

end Joint.ModuleSupport
