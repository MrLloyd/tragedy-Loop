import Protagonist.ModulePlacedImpactMessages

/-! 事件提交写入密钥日期的原式取同一个曝光列，并受同轮、末日及第二轮限制。 -/
namespace Joint.ModuleSupport.Delta.KeyImpact
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence Rule.Source Rule.Agree Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

variable {xs : List Item}

def active (s : State) (p : Actor) := p.2 == "密钥" && decide (loopN s ≤ 2)

theorem keys_read (st : Stored snap.now xs) (clock : CalendarAt s snap) :
    eval lib snap env Event.keys = .ok (.many .seq (.pair cardT roleT)
      (((exposed xs).filter (active s)).map exposure)) := by
  have eq : ((exposed xs).filter (active s)).map exposure =
      (exposed xs).flatMap (fun p => if active s p then [exposure p] else []) := by
    generalize exposed xs = ys
    induction ys with
    | nil => rfl
    | cons y ys ih => by_cases h : active s y <;> simp [h,ih]
  rw [eq]
  apply flat_rows (all_exposed st)
  rintro ⟨a,b⟩ _ prev
  refine ⟨.pair cardT roleT,?_⟩
  by_cases h : b = "密钥" <;> by_cases bound : loopN s ≤ 2 <;>
    simp [E.eq,E.one,E.empty,E.first,E.second,role,E.key,v,eval,exposure,active,need,List.lookup_cons,h,
      both,E.b,Casting.le,E.n,Casting.f,readAt,clock.loop,bound,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] <;> rfl

def due (s : State) := fun (_ : Actor) => [V.n (dayN s + 1)]

theorem pending (st : Stored snap.now xs) (clock : CalendarAt s snap) :
    eval lib snap env (Event.freshExposure Dusk.tomorrow) =
      .ok (.many .seq .nat (((exposed xs).filter (active s)).flatMap (due s))) := by
  apply flat_rows (keys_read st clock)
  intro x p prior
  refine ⟨.nat,?_⟩
  rw [E.one,eval.eq_4,Dusk.tomorrow,inc,eval.eq_5,field_now clock.day,E.n,eval.eq_1];rfl

theorem issued {k} : V.n k ∈ ((exposed xs).filter (active s)).flatMap (due s) ↔
    loopN s ≤ 2 ∧ (∃ p ∈ exposed xs, p.2 = "密钥") ∧ dayN s + 1 = k := by
  simp only [List.mem_flatMap,List.mem_filter,due,List.mem_singleton,V.n.injEq,active,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨member,ok,bound⟩,eq⟩
    exact ⟨bound,⟨p,member,ok⟩,eq.symm⟩
  · rintro ⟨bound,⟨p,member,ok⟩,eq⟩
    exact ⟨p,⟨member,ok,bound⟩,eq.symm⟩

theorem dates_written {v}
    (st : Stored snap.now xs) (clock : CalendarAt s snap)
    (read : eval lib snap env dates = .ok v)
    (actual : t.now.lookup "keyDays" = some v) :
    marked s t (∃ p ∈ exposed xs, p.2 = "密钥") := by
  have less : eval lib snap env (lt (f "day") (f "days")) =
      .ok (.b (decide (dayN s < daysN s))) :=
    Death.eval_at_bin .lt (field_now clock.day) (field_now clock.days)
  rw [dates,Death.eval_cond less,E.cat,eval.eq_5,field_now clock.keys,pending st clock] at read
  intro k small
  by_cases next : dayN s < daysN s <;>
    simp only [next,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,Bind.bind,Except.bind,
      Binary.apply] at read <;> cases read <;>
    simp only [gotKey,Invariant.items,actual,V.pack,arrange,List.mem_append,issued] <;>
    simp [show dayN s + 1 ≠ k by omega]

theorem impact_mark (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 311)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    marked s t (rawKey a old) := by
  obtain ⟨xs,st⟩ := stored init prev full
  obtain ⟨b,prior,writing⟩ := body_of h point
  have clock := (time_usable h full (by rw [keyWrites,point];decide)).1
  obtain ⟨_,read,actual⟩ := patch_at h ran writing
  have batch := moved h prior st
  rw [key_of_body auth batch b h.decoded]
  exact dates_written batch clock read actual

end Joint.ModuleSupport.Delta.KeyImpact
