import Inverse.Incremental

namespace Inverse
open Lean Rule

/-- 一个本地会话固定视角和起始表。history 来自 normalizeHistory。 -/
structure Session where
  audience : Audience
  starts : List String
  history : String
  cache : Incremental.Cache audience starts

namespace Session

private def views (a : Audience) (h : String) : Result (List Json) := do
  let j ← Json.parse h
  match a with
  | .team => return (← j.getArr?).toList
  | _ => return [j]

/-- 只比较规范化后的初见和逐席消息，允许某席没有新增消息。 -/
private def checkAppend (a : Audience) (old new : String) : Result Unit := do
  let before ← views a old
  let after ← views a new
  if before.length != after.length then throw "观察席位数不符"
  for x in before, y in after do
    if (← x.getObjVal? "initial").compress != (← y.getObjVal? "initial").compress then
      throw "初见已改变，请重新开始"
    let xs ← x.getObjValAs? (List Observation.Message) "messages"
    let ys ← y.getObjValAs? (List Observation.Message) "messages"
    unless xs.isPrefixOf ys do throw "过去的消息已改变，请重新开始"

private def run {a : Audience} {ws : List String} (c : Incremental.Cache a ws)
    (h : String) (d : Nat) : Result (Session × Hits) := do
  if d < c.depth then throw "阶段不能回退"
  let (next,hits) := Incremental.atStage c h d
  return (⟨a,ws,h,next⟩,hits)

def create (a : Audience) (ws : List String) (h : String) (d : Nat) :=
  run (Incremental.initial a ws) h d

def advance (s : Session) (a : Audience) (h : String) (d : Nat) :
    Result (Session × Hits) := do
  if a ≠ s.audience then throw "续算不能改变观察视角"
  checkAppend a s.history h
  run s.cache h d

/-- 将绝对阶段等价性传到实际入口。检查失败没有成功回包。 -/
private theorem run_iff {a : Audience} {ws : List String} {c : Incremental.Cache a ws}
    {h : String} {d : Nat} {s : Session} {xs : Hits}
    (ok : run c h d = .ok (s,xs)) :
    s.audience = a ∧ s.starts = ws ∧ s.history = h ∧ s.cache.depth = d ∧
    ∀ key, key ∈ keys xs ↔ key ∈ keys (stage a h ws d) := by
  unfold run at ok
  by_cases hd : d < c.depth
  · rw [if_pos hd] at ok
    contradiction
  · have hd' := Nat.le_of_not_lt hd
    rw [if_neg hd] at ok
    change Except.ok (_, (Incremental.atStage c h d).2) = Except.ok (s,xs) at ok
    cases ok
    exact ⟨rfl,rfl,rfl,Incremental.atStage_depth c h hd',
      fun key => Incremental.atStage_iff c h key hd'⟩

theorem create_iff {a : Audience} {ws : List String} {h : String} {d : Nat}
    {s : Session} {xs : Hits} (ok : create a ws h d = .ok (s,xs)) :
    s.audience = a ∧ s.starts = ws ∧ s.history = h ∧ s.cache.depth = d ∧
    ∀ key, key ∈ keys xs ↔ key ∈ keys (stage a h ws d) :=
  run_iff ok

theorem advance_iff {a : Audience} {h : String} {d : Nat}
    {s t : Session} {xs : Hits} (ok : advance s a h d = .ok (t,xs)) :
    t.audience = a ∧ t.starts = s.starts ∧ t.history = h ∧ t.cache.depth = d ∧
    ∀ key, key ∈ keys xs ↔ key ∈ keys (stage a h s.starts d) := by
  unfold advance at ok
  by_cases ha : a = s.audience
  · subst a
    simp only [ne_eq,not_true_eq_false,if_false] at ok
    cases he : checkAppend s.audience s.history h with
    | error e => rw [he] at ok; contradiction
    | ok u =>
      rw [he] at ok
      exact run_iff (c := s.cache) (h := h) ok
  · rw [if_pos ha] at ok
    contradiction

end Session
end Inverse
