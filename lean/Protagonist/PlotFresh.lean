import Protagonist.PlotLedger
import Rules.ProgressStamp
import Rules.PowerRequestsBase

/-! 按真实 G12.disposable 的取表分支核定整轮额度。FS.R6 的日期相异不解禁。
    角色额度则沿正式阶段、日期和实卡名，允许另一张卡或同卡次日另付。 -/
namespace Joint.Plot
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress

def Source.owner : Source → String
  | .rumour => "FS.R6"
  | .master a => a

def Source.stamp (k : Source) (day : Nat) : V :=
  receipt (.n day) (.key "文本" "5") (.key "文本" k.owner) "密"

theorem matches_r6 {lib s env owner}
    (read : eval lib s env owner = .ok (.key "文本" "FS.R6"))
    (a : Away owner "完成行" = true) (b : Away owner ("累计." ++ "完成行") = true)
    (day phase prev : V) :
    eval lib s (("完成行",receipt day phase (.key "文本" "FS.R6") "密")::
        ("累计." ++ "完成行",prev)::env)
      (matching owner "密" "轮") = .ok (.b true) := by
  have who : eval lib s (("完成行",receipt day phase (.key "文本" "FS.R6") "密")::
      ("累计." ++ "完成行",prev)::env) owner = .ok (.key "文本" "FS.R6") := by
    rw [away_eval a,away_eval b,read]
  unfold receipt at who ⊢
  rw [show "累计." ++ "完成行" = "累计.完成行" from rfl] at who
  unfold matching
  simp [every,both,E.b,E.eq,E.first,E.second,eval.eq_6,eval.eq_5,eval.eq_4,
    v,eval.eq_2,txt,E.key,eval.eq_1,Bind.bind,Except.bind,Unary.apply,Binary.apply,
    Pure.pure,Except.pure,who,List.lookup_cons,need]

theorem fresh_r6 {lib s env owner}
    (read : eval lib s env owner = .ok (.key "文本" "FS.R6"))
    (a : Away owner "完成行" = true) (b : Away owner ("累计." ++ "完成行") = true)
    (allowed : eval lib s env (Round.fresh owner "密" "轮") = .ok (.b true))
    (day phase : V) :
    receipt day phase (.key "文本" "FS.R6") "密" ∉ Invariant.items s.now "actDone" := by
  intro posted
  obtain ⟨_,_,run⟩ := Finale.Answers.empty_run
    (x := keep "完成行" (f "actDone") Round.stampT (matching owner "密" "轮")) allowed
  obtain ⟨_,_,_,raw,eq,forward,_⟩ := flat_trace run
  cases eq
  rw [f,eval.eq_3,readAt] at raw
  simp only [Invariant.items,need_hit raw] at posted
  obtain ⟨_,⟨prev,_,_,step⟩,sub⟩ := forward _ posted
  have accepted := matches_r6 read a b day phase prev
  rw [Death.eval_cond accepted,if_pos rfl,E.one,eval.eq_4] at step
  obtain ⟨_,_,one⟩ := ok_bind step
  cases one
  exact List.not_mem_nil (sub (List.mem_singleton_self _))

/-- 直接使用进入正式表的任意行。即使旧账日期与当前日不同，依然排除第二次。 -/
theorem disposable_fresh {lib s env out item}
    (owner : eval lib s env (text (v "发动条文")) = .ok (.key "文本" "FS.R6"))
    (run : eval lib s env (Round.disposable (v "发动条文")) = .ok out)
    (mem : Has item out) (day phase : V) :
    receipt day phase (.key "文本" "FS.R6") "密" ∉ Invariant.items s.now "actDone" := by
  obtain ⟨_,_,_,_,sites,hit,_⟩ := Rule.Ledger.Power.flat_member run mem
  apply fresh_r6 owner (by decide) (by decide) _ day phase
  rcases or_cond sites with ⟨other,_⟩|⟨_,remaining⟩
  · obtain ⟨_,read,fixed⟩ := equal_values (checked_both other).1
    rw [rule,E.key,eval.eq_1] at fixed
    cases fixed
    rw [text,eval.eq_4,read] at owner
    simp [Bind.bind,Except.bind,Unary.apply] at owner
  rcases or_cond remaining with ⟨test,_⟩|⟨_,remaining⟩
  · exact (checked_both test).1
  rcases or_cond remaining with ⟨test,_⟩|⟨_,none⟩
  · exact (checked_both test).1
  exact False.elim (Rule.Ledger.Power.void none hit)

def Unspent (r : Row) (k : Source) (day : Nat) := ∀ prev,
  k.date prev = k.date day → k.stamp prev ∉ Invariant.items r "actDone"

theorem unspent_r6 {lib s env out item}
    (read : eval lib s env (text (v "发动条文")) = .ok (.key "文本" "FS.R6"))
    (run : eval lib s env (Round.disposable (v "发动条文")) = .ok out)
    (mem : Has item out) (day : Nat) : Unspent s.now .rumour day :=
  fun d _ => disposable_fresh read run mem (.n d) (.key "文本" "5")

theorem unspent_master {lib s env owner card day}
    (read : eval lib s env owner = .ok (.key "文本" card))
    (a : Away owner "完成行" = true) (b : Away owner ("累计." ++ "完成行") = true)
    (allowed : eval lib s env (Round.fresh owner "密") = .ok (.b true))
    (whenAt : s.now.lookup "day" = some (.n day))
    (stage : s.now.lookup "phase" = some (.key "文本" "5")) :
    Unspent s.now (.master card) day := by
  intro d eq
  change d = day at eq
  subst d
  exact fresh_stamp a b allowed _ _ _ whenAt stage read

end Joint.Plot
