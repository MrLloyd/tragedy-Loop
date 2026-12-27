import HistoryRules.Basic
import Space.SafetyFrame
import Space.SafetySnapshot
import Inverse.Incremental

/-! A3。此处要求整列日历相等，包含未公开值。结果仍严格使用原授权投影。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Rule.Space.Safety Inverse
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def viewFields : Fields := ["m","talk","loops","days","d","calendar"]

private def firstRefs := ["F4.公开规则","F4.公开身份","F4.公开事件","F4.公开日历",
    "F1.规则","F1.身份","F1.事件"]

private theorem sealedFirst :
    sealedReads Round.program.library viewFields firstRefs = true := by decide +kernel

private theorem grantFirst : viewFields.all (fun k =>
    (grant Round.program.schema 0 .now k).isSome) = true := by decide +kernel

private theorem noSecret (s : Snapshot) (a : Audience) (i : String) (hi : i ∈ a.seats) :
    eval Round.program.library s [] (.call "F4.秘密许可" (.key "席" i)) =
      .ok (.b false) := by
  let rest := ((locate "F4.秘密许可" Round.program.library).map Prod.snd).getD []
  have h : locate "F4.秘密许可" Round.program.library = some
      (⟨"F4.秘密许可","席位",Deal.seatT,.bit,History.author.has (Casting.v "席位")⟩,rest) := by rfl
  rw [eval.eq_9,h,E.key,eval.eq_1]
  change eval _ s [("席位",.key "席" i)] (History.author.has (Casting.v "席位")) = _
  rw [History.author,Casting.klist,E.has,eval.eq_5,eval.eq_1,Casting.v,eval.eq_2]
  change Except.ok (V.b ([V.key "席" "J"].contains (.key "席" i))) = _
  have ne : i ≠ "J" := fun eq => author_excluded a (eq ▸ hi)
  simp [ne]

theorem related_view {a ks s t} (c d : Json) (r : Related a ks s t)
    (sub : viewFields ⊆ ks) : observeHistory a c s = observeHistory a d t := by
  apply history_congr _ r.msgs
  intro i hi
  have fixed : EqualOn (restrict Round.program.schema 0 (snapshot s))
      (restrict Round.program.schema 0 (snapshot t)) viewFields := by
    intro k hk
    obtain ⟨_,g⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp grantFirst k hk)
    simp only [restrict, snapshot, visible_lookup g, r.now k (sub hk)]
  have read := fun e => frame_eval fixed Round.program.library sealedFirst e []
  have m := read (.field .now "m") (by decide)
  have talk := read (.field .now "talk") (by decide)
  have loops := read (.field .now "loops") (by decide)
  have days := read (.field .now "days") (by decide)
  have duel := read (.field .now "d") (by decide)
  have rules := read (Casting.expr "F4.公开规则") (by decide)
  have roles := read (Casting.expr "F4.公开身份") (by decide)
  have events := read (Casting.expr "F4.公开事件") (by decide)
  have cal := read (Casting.expr "F4.公开日历") (by decide)
  simp only [Protocol.first,fun snap => noSecret snap a i hi,truth,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Bool.false_eq_true,if_false,List.mapM_cons,List.mapM_nil,
    m,talk,loops,days,duel,cal,rules,roles,events]

/-- 任意候选完整状态的窗口，仅比较实际授权的逐席历史。 -/
def Possible (a : Audience) (h : String) (c : Json) (s : State) (b : Nat) : Prop :=
  ∃ k, k ≤ b ∧ ∃ t ∈ layer Round.program s k, observeHistory a c t = .ok h

theorem possible_zero {a h c s} :
    Possible a h c s 0 ↔ observeHistory a c s = .ok h := by simp [Possible, layer]

theorem possible_next {a h c s b} :
    Possible a h c s (b+1) ↔ observeHistory a c s = .ok h ∨
      ∃ u ∈ children Round.program s, Possible a h c u b := by
  constructor
  · rintro ⟨k,hk,t,m,e⟩
    cases k with
    | zero => simp [layer] at m; exact .inl (m ▸ e)
    | succ k =>
      rw [Incremental.layer_first] at m
      obtain ⟨u,p,q⟩ := List.mem_flatMap.mp m
      exact .inr ⟨u,p,k,by omega,t,q,e⟩
  · rintro (e|⟨u,p,k,hk,t,m,e⟩)
    · exact ⟨0,by omega,s,by simp [layer],e⟩
    · exact ⟨k+1,by omega,t,by rw [Incremental.layer_first]; exact List.mem_flatMap.mpr ⟨u,p,m⟩,e⟩

end HistoryRules
