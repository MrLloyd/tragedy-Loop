import Protagonist.ModulePlacedDeath

/-! G4.死时全消息与 LL.I6/次日限牌读取同一来源。可选宣言步与清理步
    不混入提交，自动提交和显式提交按同一批证明。 -/
namespace Joint.ModuleSupport.Delta.KeyDeath
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Dusk Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {xs : List Person}

def dates := (f "keyDays").cat
  (.cond (lt (f "day") (f "days")) (keyDates tomorrow) (.empty .seq .nat))

def due (day : Nat) := fun (_ : Person) => [V.n (day+1)]

theorem scheduled (ps : People snap xs) (clock : CalendarAt s snap) :
    eval lib snap env (collect "密钥卡" (deathRole "密钥") .nat tomorrow) =
      .ok (.many .seq .nat ((xs.filter key).flatMap (due (dayN s)))) := by
  apply flat_rows (kept ps)
  intro x p prior
  refine ⟨.nat,?_⟩
  rw [E.one,eval.eq_4,tomorrow,inc,eval.eq_5,field_now clock.day,E.n,eval.eq_1];rfl

theorem issued {k} : V.n k ∈ (xs.filter key).flatMap (due (dayN s)) ↔
    (∃ p ∈ xs, key p = true) ∧ dayN s + 1 = k := by
  simp only [List.mem_flatMap,List.mem_filter,due,List.mem_singleton,V.n.injEq]
  constructor
  · rintro ⟨p,⟨member,ok⟩,eq⟩
    exact ⟨⟨p,member,ok⟩,eq.symm⟩
  · rintro ⟨⟨p,member,ok⟩,eq⟩
    exact ⟨p,⟨member,ok⟩,eq.symm⟩

theorem dates_written {v}
    (ps : People snap xs) (clock : CalendarAt s snap)
    (read : eval lib snap env dates = .ok v)
    (actual : t.now.lookup "keyDays" = some v) : marked s t (∃ p ∈ xs, key p = true) := by
  have less : eval lib snap env (lt (f "day") (f "days")) =
      .ok (.b (decide (dayN s < daysN s))) :=
    Death.eval_at_bin .lt (field_now clock.day) (field_now clock.days)
  have bound : eval lib snap env (Casting.le (f "loop") (.n 2)) =
      .ok (.b (decide (loopN s ≤ 2))) := by
    rw [Casting.le,eval.eq_5,field_now clock.loop,E.n,eval.eq_1];rfl
  rw [dates,E.cat,eval.eq_5,field_now clock.keys,Death.eval_cond less,keyDates,Death.eval_cond bound,
    scheduled ps clock] at read
  intro k small
  by_cases next : dayN s < daysN s <;> by_cases active : loopN s ≤ 2 <;>
    simp only [next,active,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,E.empty,
      eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply] at read <;> cases read <;>
    simp only [gotKey,Invariant.items,actual,V.pack,arrange,List.mem_append,issued] <;> simp [active] <;> omega

def points := [109,503,510,312,216,222]
def tested (n : Node) :=
  !points.contains n.point ||
  ((stableField n "keyDays" && Tagged.clean 0 (fun _ => false) false none n.effect.messages) ||
  (sameE n.effect.messages (expr "G4.死时全消息") && Agree.containsWrite n.effect.patch "keyDays"
    (expr "LL.I6/次日限牌") && Rule.Source.prior n "deathOrigins"))

theorem checked : program.nodes.all tested := by decide +kernel

def Was (s : State) (m : Message) :=
  ∃ p, orig p ∈ Invariant.items s.now "deathOrigins" ∧ m = notice p ∧ (key p = true ∨ rises p = true)

theorem trigger_mark (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point ∈ points)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    (∀ m ∈ old, m.kind = "揭示" → Was s m) ∧ marked s t (rawKey a old) := by
  have check := List.all_eq_true.mp checked _ h.node
  unfold tested at check
  simp only [List.contains_iff_mem.mpr point,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true] at check
  have read := h.read
  rw [Rule.Source.actual_view h.node] at read
  rcases check with ⟨stable,quiet⟩|⟨⟨msg,write⟩,prior⟩
  · have none : ∀ m ∈ old, m.kind ≠ "揭示" := by
      intro m mem label
      have clean := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
        (Tagged.none_acc env) quiet read
      obtain ⟨y,z,has,_⟩ := message_value h.decoded mem
      rw [label] at has
      exact (by decide : Tagged.allowed 0 "揭示" ≠ true) (clean _ has _ _ rfl _ _ rfl)
    have off : ¬rawKey a old := by rintro ⟨m,mem,_,kind,_⟩;exact none _ mem kind
    refine ⟨fun m mem kind => False.elim (none _ mem kind),?_⟩
    intro d _
    simp [gotKey,Invariant.items,kept_field ran stable,off]
  · obtain ⟨_,_,installed⟩ := h.before
    obtain ⟨xs,ps⟩ := people_at (install_complete full installed)
    have query : Linked program.library "G4.死时全消息" "_单位" triggerMessages := ⟨_,_,rfl,rfl,rfl⟩
    rw [sameE_eq msg,unit_call query] at read
    constructor
    · intro m mem kind
      obtain ⟨p,inside,rfl,active⟩ := message_source ps read h.decoded mem kind
      have row := ps
      rw [People,Rule.Source.view,restrict,visible_lookup
        (show grant program.schema 310 .now "deathOrigins" = some (.many .seq Death.originT) from rfl),
        h.frame prior] at row
      exact ⟨p,by rw [Invariant.items,row]; exact List.mem_map_of_mem inside,rfl,active⟩
    · have source : keyWrites n.node := by
        unfold keyWrites
        apply Bool.or_eq_true_iff.mpr
        left
        simp only [points,List.mem_cons,List.not_mem_nil,or_false] at point
        rcases point with hp|hp|hp|hp|hp|hp <;> rw [hp] <;> decide
      have link : Linked program.library "LL.I6/次日限牌" "_单位" dates := ⟨_,_,rfl,rfl,rfl⟩
      obtain ⟨_,wrote,now⟩ := patch_at h ran (Agree.containsWrite_mem write)
      rw [unit_call link] at wrote
      rw [propext (key_notice auth ps read h.decoded)]
      exact dates_written ps (time_usable h full source).1 wrote now

end Joint.ModuleSupport.Delta.KeyDeath
