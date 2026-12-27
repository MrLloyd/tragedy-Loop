import Inverse.RetuneMachine

/-! 连接正式 start、首见消息与主人公观察。仅公开初见字段需要相同。 -/
namespace Inverse.Retune
open Lean Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private def base (r : Row) : Snapshot :=
  let full := r ++ Flow.seed ++ Round.extra
  ⟨full,full,[],[]⟩

private theorem base_eq {r t} (h : RowEq r t) : FrameEq (base r) (base t) := by
  have rows : RowEq (r ++ Flow.seed ++ Round.extra) (t ++ Flow.seed ++ Round.extra) := by
    intro k hk ht
    simp only [List.lookup_append,h k hk ht]
  exact ⟨rows,rows,.nil⟩

private def values (s : Snapshot) : Result Row :=
  Deal.initialWrites.mapM fun w => do
    writeCheck ⟨Round.program.schema,0,Round.program.library⟩ w
    let v ← eval Round.program.library (view s 0) [] (Casting.expr w.root)
    return (w.field,v)

private theorem values_eq {s t : Snapshot} (h : FrameEq s t) : values s = values t := by
  apply mapM_eq
  intro w hw
  have m : Casting.expr w.root ∈ OpeningReads.terms :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
  rw [h.expr 0 m]

theorem init_sim {r t : Row} (eq : RowEq r t) {s : State}
    (init : SharedChecks.initRow r = .ok s) :
    ∃ u, SharedChecks.initRow t = .ok u ∧ StateEq s u := by
  have eq' := base_eq eq
  unfold SharedChecks.initRow at init ⊢
  obtain ⟨xs,hxs,init⟩ := ok_bind init
  obtain ⟨snap,hs,init⟩ := ok_bind init
  cases init
  obtain ⟨other,ho,he⟩ := eq'.install hs
  refine ⟨⟨other.now,pcAt "首队长",[]⟩,?_,⟨he.now,rfl,.nil,rfl,rfl⟩⟩
  apply bind_ok ((values_eq eq').symm.trans hxs)
  apply bind_ok ho
  rfl

theorem start_sim {c d : Json} {r t : Row} {s : State}
    (hc : Casting.parse c = .ok r) (hd : Casting.parse d = .ok t)
    (eq : RowEq r t) (init : start c = .ok s) :
    ∃ u, start d = .ok u ∧ StateEq s u := by
  rw [← SharedChecks.initRow_eq hc] at init
  rw [← SharedChecks.initRow_eq hd]
  exact init_sim eq init

private def fields := ["m","talk","loops","days","d","calendar"]
private def roots := ["F4.公开日历","F4.公开规则","F4.公开身份","F4.公开事件",
  "F1.规则","F1.身份","F1.事件"]

private theorem fixedRoots : sealedReads Round.program.library fields roots = true := by
  decide +kernel

private theorem public_only (s : Snapshot) (i : String) (hi : i ≠ "J") :
    eval Round.program.library s [] (.call "F4.秘密许可" (.key "席" i)) =
      .ok (.b false) := by
  let rest := ((locate "F4.秘密许可" Round.program.library).map Prod.snd).getD []
  have found : locate "F4.秘密许可" Round.program.library = some
      (⟨"F4.秘密许可","席位",Deal.seatT,.bit,History.author.has (Casting.v "席位")⟩,rest) := by rfl
  rw [eval.eq_9,found,E.key,eval.eq_1]
  change eval _ s [("席位",.key "席" i)] (History.author.has (Casting.v "席位")) = _
  rw [History.author,Casting.klist,E.has,eval.eq_5,eval.eq_1,Casting.v,eval.eq_2]
  change Except.ok (V.b ([V.key "席" "J"].contains (.key "席" i))) = _
  simp [hi]

theorem StateEq.first {s t : State} (h : StateEq s t) (c d : Json) {i : String}
    (hi : i ≠ "J") : Protocol.first Round.program s c i = Protocol.first Round.program t d i := by
  have fixed : EqualOn (view (snapshot s) 0) (view (snapshot t) 0) fields := by
    intro k hk
    have h1 : k ≠ "extra.limit" := by rintro rfl; simp [fields] at hk
    have h2 : k ≠ "title" := by rintro rfl; simp [fields] at hk
    exact h.now.visible Round.program.schema 0 .now k h1 h2
  have read := fun e => frame_eval fixed Round.program.library fixedRoots e []
  have m := read (.field .now "m") (by decide)
  have talk := read (.field .now "talk") (by decide)
  have loops := read (.field .now "loops") (by decide)
  have days := read (.field .now "days") (by decide)
  have duel := read (.field .now "d") (by decide)
  have cal := read (Casting.expr "F4.公开日历") (by decide)
  have rules := read (Casting.expr "F4.公开规则") (by decide)
  have roles := read (Casting.expr "F4.公开身份") (by decide)
  have events := read (Casting.expr "F4.公开事件") (by decide)
  unfold view at *
  simp only [Protocol.first,public_only _ _ hi,truth,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Bool.false_eq_true,if_false,List.mapM_cons,List.mapM_nil,m,talk,loops,days,duel,cal,rules,roles,events]

/-- 每个席位仍取同一条共同路径。消息的顺序和出现次数均保持。 -/
theorem StateEq.history {s t : State} (h : StateEq s t) (a : Audience) (c d : Json) :
    observeHistory a c s = observeHistory a d t := by
  apply history_congr
  · intro i hi
    exact h.first c d (fun he => author_excluded a (he ▸ hi))
  · intro i _
    have msg := congrArg (List.flatMap (project i)) h.messages
    rw [List.flatMap_map,List.flatMap_map] at msg
    simp [observe,msg]

end Inverse.Retune
