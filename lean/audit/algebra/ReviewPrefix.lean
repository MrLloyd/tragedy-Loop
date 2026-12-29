import Rules.PrefixLaws
import Space.SafetyFrame

/-! F3–F5。完整记录不替换为末盘摘要。初见在每次查询时仍取制作时的字段，
    以任意截回点检验实际查询、可选集、审阅和再提交。 -/
namespace Rule.PrefixReview
open Machine Round Space.Cost Space.Safety
set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

def inputs := ["m","talk","loops","days","d","calendar"]
def roots := ["F4.秘密许可","F4.公开日历","F4.公开规则","F4.公开身份","F4.公开事件",
  "F1.规则","F1.身份","F1.事件"]
def read0 (s : State) := restrict program.schema 0 (snapshot s)
theorem inputs_visible : inputs.all (fun k =>
    (grant program.schema 0 .now k).isSome && (Casting.layout.map Prod.fst).contains k) := by
  decide +kernel
theorem sealed_inputs : sealedReads program.library inputs roots := by decide +kernel

theorem fixed {s t : State} (path : Reach program s t) :
    EqualOn (read0 t) (read0 s) inputs := by
  intro k h
  have info := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inputs_visible k h)
  obtain ⟨_,g⟩ := Option.isSome_iff_exists.mp info.1
  have key := List.contains_iff_mem.mp info.2
  simp only [read0,restrict,snapshot,visible_lookup g]
  induction path with
  | initial => rfl
  | extend _ e ih =>
    exact (Invariant.write_locked (p:=program) (Invariant.no_config_write _ _ _ key) e).trans ih

/-- 查询的真实初见包括配置投影与候选目录。任意长度的前进均不能改变它。 -/
theorem first {s t : State} (path : Reach program s t) (c i) :
    Protocol.first program t c i = Protocol.first program s c i := by
  have read := fun e => frame_eval (fixed path) program.library sealed_inputs e []
  have permission := read (.call "F4.秘密许可" (.key "席" i)) (by rfl)
  have m := read (.field .now "m") (by decide)
  have talk := read (.field .now "talk") (by decide)
  have loops := read (.field .now "loops") (by decide)
  have days := read (.field .now "days") (by decide)
  have d := read (.field .now "d") (by decide)
  have cal := read (Casting.expr "F4.公开日历") (by decide)
  have rules := read (Casting.expr "F4.公开规则") (by decide)
  have roles := read (Casting.expr "F4.公开身份") (by decide)
  have events := read (Casting.expr "F4.公开事件") (by decide)
  unfold read0 at *
  simp only [Protocol.first,List.mapM_cons,List.mapM_nil,permission,m,talk,loops,days,d,cal,rules,roles,events]

theorem secret (s : Snapshot) (i : String) :
    eval program.library s [] (.call "F4.秘密许可" (.key "席" i)) = .ok (.b (i == "J")) := by
  have atKey : locate "F4.秘密许可" program.library = some
      (⟨"F4.秘密许可","席位",Deal.seatT,.bit,History.author.has (Casting.v "席位")⟩,
        Event.Evidence.suffix program.library "F4.秘密许可") := by rfl
  rw [eval.eq_9,atKey,E.key,eval.eq_1]
  change eval _ s [("席位",.key "席" i)] (History.author.has (Casting.v "席位")) = _
  rw [History.author,Casting.klist,E.has,eval.eq_5,eval.eq_1,Casting.v,eval.eq_2]
  change Except.ok (V.b ([V.key "席" "J"].contains (.key "席" i))) = _
  by_cases h : i = "J" <;> simp [h]

theorem private_config (s : State) (c d i) (hero : i ≠ "J") :
    Protocol.first program s c i = Protocol.first program s d i := by
  simp only [Protocol.first,secret,show (i == "J") = false by simpa using hero,truth,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Bool.false_eq_true,if_false]

theorem silent {s t l} (edge : step program s l = .ok t) (i : String)
    (none : ∀ msgs, t.log = s.log ++ [⟨l,msgs,t.now,t.pc⟩] →
      ∀ m ∈ msgs, i ∉ m.audience) :
    observe t i t.log.length = observe s i s.log.length := by
  obtain ⟨ms,h,seen,_⟩ := exact_event edge
  have empty : project i ms = [] := by
    rw [project,List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro m hm
    simpa using none ms h m hm
  rw [seen,empty,List.append_nil]
  simp [observe]

theorem exact_cut {c start s} (init : Flow.beginGame program extra c = .ok start)
    (path : Reach program start s) (i : Nat) (hi : i ≤ s.log.length) :
    ∃ t, replay program start ((s.log.take i).map Machine.Event.label) = .ok t ∧
      t.log = s.log.take i ∧
      (∀ who j, j ≤ i → Protocol.view program t c who j = Protocol.view program s c who j) ∧
      (∀ policy xs, replay program start ((s.log.take i).map Machine.Event.label ++ xs) =
          replay program t xs ∧
        (∀ y, replay program start ((s.log.take i).map Machine.Event.label) = .ok y →
          effective program y policy = effective program t policy ∧
          ∀ l, reviewStep program y policy l = reviewStep program t policy l)) := by
  obtain ⟨t,replayed,eq,kept⟩ := History.cut (Finale.initial_control init).1 path i hi
  refine ⟨t,replayed,eq,?_,?_⟩
  · intro who j h
    rw [Protocol.view,Protocol.view,kept who j h,first (replay_reach replayed),first path]
  intro policy xs
  refine ⟨?_,?_⟩
  · rw [replay_add,replayed]
    rfl
  intro y again
  rw [replayed] at again
  cases again
  exact ⟨rfl,fun _ => rfl⟩

theorem same_trace {c s t} (left : GameReach c s) (right : GameReach c t)
    (same : s.log.map Machine.Event.label = t.log.map Machine.Event.label) :
    s = t ∧ (∀ xs, replay program s xs = replay program t xs) ∧
      (∀ i j, Protocol.view program s c i j = Protocol.view program t c i j) ∧
      (∀ policy, effective program s policy = effective program t policy) ∧
      Protocol.StateView.read s.log = Protocol.StateView.read t.log := by
  obtain ⟨a,h,u⟩ := (History.from_log c s).mp left
  obtain ⟨b,p,v⟩ := (History.from_log c t).mp right
  rw [h] at p
  cases p
  rw [same,v] at u
  cases u
  exact ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,rfl⟩

#print axioms first
#print axioms secret
#print axioms private_config
#print axioms silent
#print axioms exact_cut
#print axioms same_trace

/-- F4 组串按整步拼接。即使两边相邻回执属于同一席，也不跨边重分组。 -/
theorem groups_append (ids : Seats) (xs ys : List Machine.Event) :
    Protocol.choiceGroups ids (xs ++ ys) =
      Protocol.choiceGroups ids xs ++ Protocol.choiceGroups ids ys := by
  simp only [Protocol.choiceGroups, List.filterMap_append]

/-- 从联合组串投影某一列时再删零，等于直接询问该席。 -/
theorem groups_narrow (pre post : Seats) (i : String) (xs : List Machine.Event) :
    (Protocol.choiceGroups (pre ++ i :: post) xs).filterMap
      (fun row => let n := row[pre.length]?.getD 0
                  if n != 0 then some [n] else none) =
    Protocol.choiceGroups [i] xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [show e :: xs = [e] ++ xs from rfl, groups_append, groups_append, List.filterMap_append, ih]
    let count := fun j => (project j e.messages).countP (fun m => m.1 == "选择")
    have col : ((pre ++ i :: post).map count)[pre.length]? = some (count i) := by
      simp
    by_cases h : count i = 0
    · unfold count at h
      cases pos : ((pre ++ i :: post).map count).any (· != 0) <;>
        unfold count at pos col <;>
        simp only [Protocol.choiceGroups, List.filterMap_cons, List.filterMap_nil, pos, col,
          Bool.false_eq_true, if_true, if_false] <;>
        simp [count, h]
    · have pos : ((pre ++ i :: post).map count).any (· != 0) = true := by
        apply List.any_eq_true.mpr
        exact ⟨count i, List.mem_map.mpr ⟨i, by simp, rfl⟩, by simpa using h⟩
      simp only [Protocol.choiceGroups, List.filterMap_cons, List.filterMap_nil, pos, col]
      simp [count] at h ⊢
      simp [h]

/-- 同一截回点既保持授权消息，也保持跨席选择组和拒绝未授权请求的行为。 -/
theorem grouped_cut {c start s} (init : Flow.beginGame program extra c = .ok start)
    (path : Reach program start s) (i : Nat) (hi : i ≤ s.log.length) :
    ∃ t, replay program start ((s.log.take i).map Machine.Event.label) = .ok t ∧
      ∀ a allowed j, j ≤ i →
        Protocol.groupedView program t c a allowed j =
          Protocol.groupedView program s c a allowed j := by
  obtain ⟨t, replayed, eq, kept, _⟩ := exact_cut init path i hi
  refine ⟨t, replayed, ?_⟩
  intro a allowed j hj
  have same := fun who => kept who j hj
  simp only [Protocol.groupedView, same, eq, List.take_take, Nat.min_eq_left hj]

#print axioms groups_append
#print axioms groups_narrow
#print axioms grouped_cut
end Rule.PrefixReview
