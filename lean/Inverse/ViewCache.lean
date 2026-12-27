import Inverse.Observation
import Space.SafetyFrame
import Space.SafetySnapshot

/-! 只在主人公授权投影的充分输入相等时复用核验结果。
    见 docs/inverse/shared-checks.md。缓存不保存隐藏配置和可继续推演的状态。 -/
namespace Inverse.ViewCache
open Lean Rule Rule.Machine Rule.Space.Safety

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private def fields := ["m","talk","loops","days","d"]
private def roots := ["F4.公开规则","F4.公开身份","F4.公开事件","F1.规则","F1.身份","F1.事件"]
private def view0 (s : State) := restrict Round.program.schema 0 (snapshot s)

private theorem granted : ("calendar" :: fields).all (fun k =>
    (grant Round.program.schema 0 .now k).isSome) = true := by decide +kernel

private theorem lookup (s : State) (k : String) (hk : k ∈ "calendar" :: fields) :
    (view0 s).now.lookup k = s.now.lookup k := by
  obtain ⟨_,g⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp granted k hk)
  exact visible_lookup g s.now

private theorem fixedRoots : sealedReads Round.program.library fields roots = true := by
  decide +kernel

private theorem calendarRoot :
    sealedReads Round.program.library ["calendar"] ["F4.公开日历"] = true := by
  decide +kernel

/-- 只比较公开日历的实际值及可能的错误。未选中真实事件、当事人和秘密说明。 -/
private def calendar (s : State) : Result V :=
  eval Round.program.library ⟨s.now,[],[],[]⟩ [] (Casting.expr "F4.公开日历")

private theorem calendar_eq (s : State) :
    eval Round.program.library (view0 s) [] (Casting.expr "F4.公开日历") = calendar s := by
  have fixed : EqualOn (view0 s) ⟨s.now,[],[],[]⟩ ["calendar"] := by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact lookup s _ List.mem_cons_self
  exact frame_eval fixed _ calendarRoot _ [] (by rfl)

private theorem permission (s : Snapshot) (i : String) :
    eval Round.program.library s [] (.call "F4.秘密许可" (.key "席" i)) =
      .ok (.b (i == "J")) := by
  let rest := ((locate "F4.秘密许可" Round.program.library).map Prod.snd).getD []
  have found : locate "F4.秘密许可" Round.program.library = some
      (⟨"F4.秘密许可","席位",Deal.seatT,.bit,History.author.has (Casting.v "席位")⟩,rest) := by rfl
  rw [eval.eq_9,found,E.key,eval.eq_1]
  change eval _ s [("席位",.key "席" i)] (History.author.has (Casting.v "席位")) = _
  rw [History.author,Casting.klist,E.has,eval.eq_5,eval.eq_1,Casting.v,eval.eq_2]
  change Except.ok (V.b ([V.key "席" "J"].contains (.key "席" i))) = _
  by_cases h : i = "J" <;> simp [h]

private def asSum : Result V → Sum String V
  | .ok v => .inr v
  | .error e => .inl e

private structure Input where
  publicFields : List (Option V)
  days : Sum String V
  messages : List (Option (List Observation.Message))
  deriving DecidableEq

private def input (a : Audience) (s : State) : Input :=
  ⟨fields.map (fun k => s.now.lookup k), asSum (calendar s),
    a.seats.map (fun i => observe s i s.log.length)⟩

private theorem congruent {a : Audience} {s t : State} (c d : Json)
    (same : input a s = input a t) :
    observeHistory a c s = observeHistory a d t := by
  obtain ⟨values,days,ms⟩ := Input.mk.inj same
  have dates : calendar s = calendar t := by
    cases hs : calendar s <;> cases ht : calendar t <;> simp [asSum,hs,ht] at days ⊢
    all_goals exact days
  have fixed : EqualOn (view0 s) (view0 t) fields := by
    intro k hk
    have m := List.mem_cons_of_mem "calendar" hk
    rw [lookup s k m,lookup t k m]
    exact List.map_eq_map_iff.mp values k hk
  apply history_congr _ (List.map_eq_map_iff.mp ms)
  intro i hi
  have hero : (i == "J") = false := by
    have ne : i ≠ "J" := fun eq => author_excluded a (eq ▸ hi)
    simpa using ne
  have read := fun e => frame_eval fixed Round.program.library fixedRoots e []
  have m := read (.field .now "m") (by decide)
  have talk := read (.field .now "talk") (by decide)
  have loops := read (.field .now "loops") (by decide)
  have days' := read (.field .now "days") (by decide)
  have duel := read (.field .now "d") (by decide)
  have rules := read (Casting.expr "F4.公开规则") (by decide)
  have roles := read (Casting.expr "F4.公开身份") (by decide)
  have events := read (Casting.expr "F4.公开事件") (by decide)
  have cal := (calendar_eq s).trans (dates.trans (calendar_eq t).symm)
  unfold view0 at *
  simp only [Protocol.first,permission,hero,truth,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Bool.false_eq_true,if_false,List.mapM_cons,List.mapM_nil,m,talk,loops,days',duel,cal,rules,roles,events]

private def test (a : Audience) (h : String) (c : Json) (s : State) :=
  (observeHistory a c s).map (fun v => v == h)

private structure Entry (a : Audience) (h : String) where
  key : Input
  value : Result Bool
  valid : ∀ c s, input a s = key → value = test a h c s

structure Cache (a : Audience) (h : String) where
  private entries : List (Entry a h)

def empty (a : Audience) (h : String) : Cache a h := ⟨[]⟩

/-- 最近四种输入足以覆盖常见的授牌差异与 LL 私信。淘汰只影响复用次数。 -/
def check {a h} (cache : Cache a h) (c : Json) (s : State) : Result Bool × Cache a h :=
  let k := input a s
  match cache.entries.find? (fun e => decide (k = e.key)) with
  | some e => (e.value, cache)
  | none =>
    let v := test a h c s
    let entry : Entry a h := ⟨k,v,fun d t eq => by
      unfold v test
      rw [congruent c d eq.symm]⟩
    (v,⟨entry :: cache.entries.take 3⟩)

theorem check_eq {a h} (cache : Cache a h) (c : Json) (s : State) :
    (check cache c s).1 = (observeHistory a c s).map (fun v => v == h) := by
  simp only [check]
  split
  · rename_i e m
    have eq := List.find?_some m
    exact e.valid c s (of_decide_eq_true eq)
  · rfl

end Inverse.ViewCache
