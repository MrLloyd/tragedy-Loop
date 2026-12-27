import Rules.Dusk
import Finite.DeathArea

/-! 轮末分流不能用阶段 9 入口的值，也不能用本轮是否曾达到阈值。
    条件、分支、升槽、完成均对实际 E 的统一求值陈述。 -/
namespace Rule.Dusk
open Casting
set_option maxRecDepth 4096

theorem close_exact (lib : Library) (s : Snapshot) (done wm : Bool) (ex : Nat) :
    eval lib s [("尾条件",.pair (.b done) (.pair (.b wm) (.n ex)))] closeTest.body =
      .ok (.b true) ↔ done ∧ wm ∧ 4 ≤ ex := by
  simp only [closeTest,v,le,E.first,E.second,E.n,eval]
  change Except.ok (V.b (done && (wm && decide (4 ≤ ex)))) = Except.ok (.b true) ↔ _
  simp

theorem real_rise (lib : Library) (s : Snapshot) (ex n : Nat) :
    eval lib s [("增加",.pair (.n ex) (.n n))] rise.body = .ok (.n (ex+n)) := by
  simp only [rise,v,E.first,E.second,eval]
  rfl

theorem no_cap (lib : Library) (s : Snapshot) (ex n : Nat) (h : ex+n > 30) :
    eval lib s [("增加",.pair (.n ex) (.n n))] rise.body ≠ .ok (.n 30) := by
  rw [real_rise]
  simp [Nat.ne_of_gt h]

def endArg (fail wm : Bool) (ex left : Nat) (duel : Bool) : V :=
  .pair (.b fail) (.pair (.b wm) (.pair (.n ex) (.pair (.n left) (.b duel))))

def resultCode (fail wm : Bool) (ex left : Nat) (duel : Bool) :=
  if fail then
    if 0 < left ∧ ¬ (wm = true ∧ 4 ≤ ex) then "下一轮"
    else if duel then "决战准备" else "J胜"
  else "胜利"

theorem route_exact (lib : Library) (s : Snapshot) (fail wm : Bool) (ex left : Nat) (duel : Bool) :
    eval lib s [("终轮",endArg fail wm ex left duel)] route.body =
      .ok (.key "文本" (resultCode fail wm ex left duel)) := by
  let env : Row := [("终轮",endArg fail wm ex left duel)]
  let a := E.var "终轮"
  have hf : eval lib s env a.first = .ok (.b fail) := by
    simp only [a,E.first,eval]; rfl
  have hr : eval lib s env (.bin .and (lt (.n 0) a.second.second.second.first)
      (no (.bin .and a.second.first (le (.n 4) a.second.second.first)))) =
      .ok (.b (decide (0 < left) && !(wm && decide (4 ≤ ex)))) := by
    simp only [a,E.first,E.second,no,lt,le,E.n,eval]; rfl
  have hd : eval lib s env a.second.second.second.second = .ok (.b duel) := by
    simp only [a,E.second,eval]; rfl
  simp only [route,v,resultCode]
  rw [Death.eval_cond hf,Death.eval_cond hr,Death.eval_cond hd]
  have h : (decide (0 < left) && !(wm && decide (4 ≤ ex))) = true ↔
      0 < left ∧ ¬ (wm = true ∧ 4 ≤ ex) := by cases wm <;> simp
  simp only [h,txt,E.key,eval]
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem skipped_if_failed (lib : Library) (s : Snapshot) (ex left : Nat)
    (duel : Bool) (h : ex ≥ 4) :
    eval lib s [("终轮",endArg true true ex left duel)] route.body =
      .ok (.key "文本" (if duel then "决战准备" else "J胜")) := by
  simp [route_exact,resultCode,h]

theorem guard_and_no_failure (lib : Library) (s : Snapshot) (ex left : Nat) (duel : Bool) :
    eval lib s [("终轮",endArg false true ex left duel)] route.body =
      .ok (.key "文本" "胜利") := by simp [route_exact,resultCode]

theorem fall_restores (lib : Library) (s : Snapshot) (ex left : Nat)
    (duel : Bool) (h : ex < 4) (hl : 0 < left) :
    eval lib s [("终轮",endArg true true ex left duel)] route.body =
      .ok (.key "文本" "下一轮") := by simp [route_exact,resultCode,hl,Nat.not_le_of_gt h]

def tailArg (done more cut : Bool) : V := .pair (.b done) (.pair (.b more) (.b cut))

theorem classify_exact (lib : Library) (s : Snapshot) (done more cut : Bool) :
    eval lib s [("尾",tailArg done more cut)] classify.body =
      .ok (.key "文本" (if done then "已完成"
         else if more then (if cut then "中断" else "续") else "完成")) := by
  cases done <;> cases more <;> cases cut <;>
    simp only [classify,v,E.first,E.second,txt,E.key,eval] <;> rfl

theorem completion_exact (lib : Library) (s : Snapshot) (done more cut : Bool) :
    eval lib s [("尾",tailArg done more cut)] classify.body =
      .ok (.key "文本" "完成") ↔ done = false ∧ more = false := by
  rw [classify_exact]
  simp only [Except.ok.injEq,V.key.injEq]
  cases done <;> cases more <;> cases cut <;> decide

theorem interrupt_exact (lib : Library) (s : Snapshot) (done more cut : Bool) :
    eval lib s [("尾",tailArg done more cut)] classify.body =
      .ok (.key "文本" "中断") ↔ done = false ∧ more ∧ cut := by
  rw [classify_exact]
  simp only [Except.ok.injEq,V.key.injEq]
  cases done <;> cases more <;> cases cut <;> decide

end Rule.Dusk
