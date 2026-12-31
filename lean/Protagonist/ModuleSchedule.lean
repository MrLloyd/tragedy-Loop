import Protagonist.ModuleBridge
import Protagonist.CastProof

/-! 直接展开生产调度的观察调用。逐原位给出共同赋值判据，
    区分未出现的地址、局部无支持的暂缓和真实返回的候选。 -/
namespace Joint.ModuleSupport
open Rule Machine Support

def Holds (ρ : Value) (fs : List Factor) : Prop := ∀ f ∈ fs, Allows ρ f

theorem holds_append (ρ : Value) (xs ys : List Factor) :
    Holds ρ (xs ++ ys) ↔ Holds ρ xs ∧ Holds ρ ys := by
  simp only [Holds,List.forall_mem_append]

theorem holds_flatMap {α : Type} (ρ : Value) (xs : List α) (f : α → List Factor) :
    Holds ρ (xs.flatMap f) ↔ ∀ x ∈ xs, Holds ρ (f x) := by
  simp [Holds,List.mem_flatMap]
  constructor
  · exact fun all x hx t ht => all _ _ hx ht
  · exact fun all t x hx ht => all _ hx _ ht

/-- 各组中身份、日历、来源始终取同一函数。即使一组有多个不同读点也不解开量词。 -/
def Requirements (c : Context) (p : Scope) (ρ : Value) : Prop :=
  Holds ρ p.cover ∧
  (∀ r ∈ c.notifications, Holds ρ (identityRows c p r) ∧
    Holds ρ (placementRows c p r) ∧ Holds ρ (LLrows c p r)) ∧
  (∀ e ∈ c.events, Holds ρ (eventRows p e) ∧ Holds ρ (fakeRows c p e)) ∧
  (∀ s ∈ c.ends, Holds ρ (endRows c p s)) ∧
  (∀ s ∈ c.starts, Holds ρ (startRows c p s))

theorem requirements_iff (c : Context) (p : Scope) (ρ : Value) :
    Holds ρ (c.factors p) ↔ Requirements c p ρ := by
  simp only [Context.factors,holds_append,holds_flatMap,noticeRows,Requirements,and_assoc,
    forall_and]

/-- 读入下标先确定同一个日历项，其余各轮再用各自的公告前状态。
    不能把第一轮的一项通过和第二轮的另一项通过拼成同一真实日历。 -/
theorem event_value {c : Context} {p : Scope} {ρ : Value} (good : Requirements c p ρ)
    {e : Section} (mem : e ∈ c.events) :
    ∃ t, readItem (items p e.date e.code) (ρ ("预定/" ++ toString e.date)) = some t ∧
      opening p e t = true := by
  have here := (good.2.2.1 _ mem).1
  simp only [eventRows,holds_append] at here
  have first := here.1.1.1 _ List.mem_cons_self
  let ts := items p e.date e.code
  let axis := dayAxis e.date ts
  let check := fun i => (readItem ts i).any (opening p e)
  change [(axis.1,ρ axis.1)] ∈ (Factor.unary (e.tag ++ "/公告") axis check).table.rows at first
  have yes := ((Factor.unary_iff _ _ _ _).mp first).2
  change (readItem ts (ρ axis.1)).any (opening p e) = true at yes
  cases h : readItem ts (ρ axis.1) with
  | none => rw [h] at yes; contradiction
  | some t =>
    rw [h] at yes
    exact ⟨t,h,yes⟩

theorem same_day {c : Context} {p : Scope} {ρ : Value} (good : Requirements c p ρ)
    {a b : Section} (first : a ∈ c.events) (later : b ∈ c.events)
    (day : a.date = b.date) (name : a.code = b.code) :
    ∃ t, t ∈ items p a.date a.code ∧ opening p a t = true ∧ opening p b t = true := by
  obtain ⟨t,ht,x⟩ := event_value good first
  obtain ⟨u,hu,y⟩ := event_value good later
  rw [← day,← name,ht] at hu
  cases hu
  unfold readItem at ht
  simp only [Bind.bind,Option.bind_eq_some] at ht
  obtain ⟨_,_,found⟩ := ht
  exact ⟨t,List.mem_of_getElem? found,x,y⟩

/-- 固定已见分支，再分别检查常量来源、正证存在与完整负证。 -/
theorem settle_iff (ρ : Value) (tag : String) (seen base : Bool) (tests : List Test) :
    Holds ρ (settle tag seen base tests) ↔
    if base then ρ "守卫" = "1" ∧ seen = true
    else if seen then
      ρ ("来源/" ++ tag) ∈ numbers tests.length ∧
      ∀ t i, (t,i) ∈ tests.zipIdx →
        ρ t.axis.1 ∈ t.axis.2 ∧ (ρ ("来源/" ++ tag) = toString i → t.holds (ρ t.axis.1) = true)
    else ∀ t ∈ tests, ρ t.axis.1 ∈ t.axis.2 ∧ t.holds (ρ t.axis.1) = false := by
  unfold settle
  split
  · simp [Holds,guard_allows]
  · split
    · exact sources_iff _ _ _
    · simp only [Holds,List.forall_mem_map]
      apply forall_congr'
      intro t
      apply forall_congr'
      intro _
      change [(t.axis.1,ρ t.axis.1)] ∈ (Factor.unary tag t.axis (!t.holds ·)).table.rows ↔ _
      rw [Factor.unary_iff]
      simp

def Supported (c : Context) (plan : Structure) (names : List String) (given : Assigned)
    (ds : Option Make.Calendar) (ex : Option Lean.Json) : Prop :=
  c.empty = true ∨ ∃ p ∈ scopes c.header.m [plan] names given ds ex,
    ∃ ρ, Requirements c p ρ

theorem observation_iff {q : Query} {t : State} {v : Joint.View} {vs : Target}
    (cols : q.target = v :: vs) (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    (plan : Structure) (names : List String) (given : Assigned)
    (ds : Option Make.Calendar) (ex : Option Lean.Json) :
    Session.observations q plan names given ds ex = true ↔
      Supported (observed t q v) plan names given ds ex := by
  have context : (observed t q v).header.m ≠ "FS" := m
  simp only [Session.observations,prepare_of_exact cols hit,Plot.Context.keep,Plot.prepare,
    cols,m,beq_iff_eq,↓reduceIte,List.isEmpty_nil,Bool.true_or,Bool.and_true,Context.keep,
    context,Bool.false_or,candidatePlans,List.any_eq_true,Supported]
  simp only [simultaneous,← requirements_iff,Holds]
  split <;> simp_all [simultaneous]

/-- 原始合法制作的任意成功重放确定以下两件事。
    每一个实读行都定位到可达整边，调度接受当且仅当同一重放的各组有联合见证。 -/
theorem replay_iff {q : Query} {root t : State} {v : Joint.View} {vs : Target}
    {j : Lean.Json} {ls : List Label} (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    (plan : Structure) (names : List String) (given : Assigned)
    (ds : Option Make.Calendar) (ex : Option Lean.Json) :
    Session.observations q plan names given ds ex = true ↔
      (∀ r, Reads (prepare q) r → ActualRead root t v.seat r) ∧
      Supported (observed t q v) plan names given ds ex := by
  rw [observation_iff cols hit m]
  refine ⟨fun sup => ⟨?_,sup⟩,fun h => h.2⟩
  intro r h
  obtain ⟨s,u,n,l,ms,a,b,c,d,e,f,g,_⟩ := replay_reads cols init run hit h
  exact ⟨s,u,n,l,ms,a,b,c,d,e,f,g⟩

/-- 对实际观察函数和原公式检查分别取证。prefix 中受试槽是语义槽，
    输出仍为同一高列地址恢复出的真实书写。 -/
theorem observed_path {q : Query} {t : State} {v : Joint.View} {vs : Target}
    (cols : q.target = v :: vs) (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    {plan : Structure} {names : List String} {days : Make.Calendar} {ex : Lean.Json}
    {one : String → Slot → Bool} {rows : List (String × List Slot)} {basis stock xs raw i code acc}
    (valid : Matching.Valid (rows.map Prod.snd) stock xs)
    (get : Matching.atIndex true (rows.map Prod.snd) stock i = some xs)
    (spell : (Make.labels basis xs).get code = some raw)
    (support : ∀ u : Assigned, u ⊆ acc ++ CastStage.named rows xs →
       Supported (observed t q v) plan names u (some days) (some ex))
    (each : ∀ p ∈ CastStage.named rows raw, one p.1 p.2 = true) :
    CastStage.path (fun u => Session.observations q plan names u (some days) (some ex))
      one basis acc rows stock i code = some (CastStage.named rows raw) := by
  exact CastStage.path_kept valid get spell (fun u hu =>
    (observation_iff cols hit m _ _ _ _ _).mpr (support u hu)) each

end Joint.ModuleSupport
