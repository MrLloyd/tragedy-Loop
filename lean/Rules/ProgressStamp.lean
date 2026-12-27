import Rules.ProgressHostReturn

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def powerKeys := ["密","主死","尸移","偏执狂","不安","友","移动","童谣","移交","杀害","尸密","失败","全死"]
def receipt (date phase person : V) (key : String) :=
  date.pair (phase.pair (person.pair (.key "文本" key)))

def Away (x : E) (k : String) := match x with
  | .un .text (.var n) => n != k
  | .lit _ => true
  | _ => false

theorem away_eval {x lib snap name} (different : Away x name = true) (v : V) (env : Row) :
    eval lib snap ((name,v)::env) x = eval lib snap env x := by
  unfold Away at different
  split at different
  · rename_i n
    have eq : (n == name) = false := by simp [bne_iff_ne.mp different]
    simp only [eval.eq_4,eval.eq_2,List.lookup_cons,eq,Bool.false_eq_true,if_false]
  · rw [eval.eq_1,eval.eq_1]
  · contradiction

def FreeAt (lib : Library) (s : Snapshot) (env : Row) (owner : E) (k : String) :=
  ∀ day phase who, s.now.lookup "day" = some day → s.now.lookup "phase" = some phase →
    eval lib s env owner = .ok who → receipt day phase who k ∉ Invariant.items s.now "actDone"

def matching (owner : E) (key span : String) :=
  let u := v "完成行"
  let sameDay := u.first.eq (f "day")
  let same := match span with
    | "日" => sameDay
    | "阶段" => both sameDay (u.second.first.eq (f "phase"))
    | _ => E.b true
  let has := if span == "轮" && key == "移动" then E.b true else u.second.second.first.eq owner
  every [same,has,u.second.second.second.eq (txt key)]

theorem matches_receipt {lib s env day phase owner person}
    (whenAt : s.now.lookup "day" = some day) (stage : s.now.lookup "phase" = some phase)
    (evalOwner : eval lib s env owner = .ok person) (a : Away owner "完成行" = true)
    (b : Away owner ("累计." ++ "完成行") = true)
    (k span : String) (prev : V) :
    eval lib s (("完成行",receipt day phase person k)::("累计." ++ "完成行",prev)::env)
      (matching owner k span) = .ok (.b true) := by
  have personRead : eval lib s (("完成行",receipt day phase person k)::("累计." ++ "完成行",prev)::env)
      owner = .ok person := by rw [away_eval a,away_eval b,evalOwner]
  unfold matching
  split <;> split <;>
    simp [every,both,E.b,E.eq,E.first,E.second,eval.eq_6,eval.eq_5,eval.eq_4,
      v,eval.eq_2,txt,E.key,eval.eq_1,Bind.bind,Except.bind,Unary.apply,Binary.apply,
      Pure.pure,Except.pure,field_now whenAt,field_now stage,personRead,List.lookup_cons,need,
      receipt] at personRead ⊢

theorem fresh_stamp {lib s env owner k span}
    (a : Away owner "完成行" = true) (b : Away owner ("累计." ++ "完成行") = true)
    (allowed : eval lib s env (Round.fresh owner k span) = .ok (.b true)) :
    FreeAt lib s env owner k := by
  intro day phase person whenAt stage who done
  obtain ⟨_,_,run⟩ := Finale.Answers.empty_run
    (x := keep "完成行" (f "actDone") Round.stampT (matching owner k span)) allowed
  obtain ⟨_,xs,_,raw,eq,forward,_⟩ := flat_trace run
  cases eq
  rw [f,eval.eq_3,readAt] at raw
  simp only [Invariant.items,need_hit raw] at done
  obtain ⟨vs,⟨prev,_,_,step⟩,sub⟩ := forward _ done
  have accepted := matches_receipt whenAt stage who a b k span prev
  rw [Death.eval_cond accepted,if_pos rfl,E.one,eval.eq_4] at step
  obtain ⟨_,_,one⟩ := ok_bind step
  cases one
  exact List.not_mem_nil (sub (List.mem_singleton_self _))

end Rule.Progress
