import HistoryRules.Batch

/-! C。阶段覆盖对全体当前和未来视角内历史成立。 -/
namespace HistoryRules
open Lean Rule Inverse Inverse.Incremental
variable {α : Type} {a : Audience} {ws : List String}

structure Answer (a : Audience) (ws : List String) where
  cache : Cache a ws
  hits : Hits
  counts : Counts
  expressions : Nat

def settleAt (w : Worker α) (c : Cache a ws) (h : String) : Answer a ws :=
  let z := run w h c.jobs
  let cache : Cache a ws := ⟨c.depth,z.jobs,fun q v key =>
    (run_future w h c.jobs q v key).trans (c.exact q v key)⟩
  ⟨cache,z.hits,z.counts,z.expressions⟩

def searchAt (w : Worker α) (c : Cache a ws) (h : String) (d : Nat) : Answer a ws :=
  settleAt w (raiseBy c (d - c.depth)) h

theorem search_depth (w : Worker α) (c : Cache a ws) (h : String) {d : Nat}
    (hd : c.depth ≤ d) : (searchAt w c h d).cache.depth = d :=
  (depth_raise c _).trans (Nat.add_sub_of_le hd)

theorem search_future (w : Worker α) (c : Cache a ws) (h : String) {d : Nat}
    (hd : c.depth ≤ d) : Exact ws d (searchAt w c h d).cache.jobs := by
  have ok := (searchAt w c h d).cache.exact
  rwa [search_depth w c h hd] at ok

theorem search_iff (w : Worker α) (c : Cache a ws) (h key : String) {d : Nat}
    (hd : c.depth ≤ d) :
    key ∈ keys (searchAt w c h d).hits ↔ key ∈ keys (stage a h ws d) := by
  rw [mem_keys,searchAt,settleAt]
  simp only [run_reads,stage_cover,depth_raise,Nat.add_sub_of_le hd]

theorem search_solution (w : Worker α) (c : Cache a ws) (h key : String) :
    (∃ d, c.depth ≤ d ∧ key ∈ keys (searchAt w c h d).hits) ↔ Solution a h key := by
  constructor
  · rintro ⟨d,le,yes⟩
    exact (solve_exact ws).mp ⟨d,(search_iff w c h key le).mp yes⟩
  · intro yes
    obtain ⟨d,m⟩ := (solve_exact ws).mpr yes
    have le := Nat.le_max_left c.depth d
    exact ⟨_,le,(search_iff w c h key le).mpr (persists (Nat.le_max_right ..) m)⟩

structure Saved where
  audience : Audience
  starts : List String
  history : String
  cache : Cache audience starts

structure ResultSet where
  saved : Saved
  hits : Hits
  counts : Counts
  expressions : Nat

def advanceTo (w : Worker α) (c : Cache a ws) (h : String) (d : Nat) : Result ResultSet := do
  if d < c.depth then throw "阶段不能回退"
  let z := searchAt w c h d
  return ⟨⟨a,ws,h,z.cache⟩,z.hits,z.counts,z.expressions⟩

def ResultSet.Ok (z : ResultSet) (a : Audience) (ws : List String) (h : String) (d : Nat) :=
  z.saved.audience = a ∧ z.saved.starts = ws ∧ z.saved.history = h ∧
  z.saved.cache.depth = d ∧ Exact z.saved.starts d z.saved.cache.jobs ∧
  ∀ key, key ∈ keys z.hits ↔ key ∈ keys (stage a h ws d)

theorem advanceTo_iff {w : Worker α} {c : Cache a ws} {h : String} {d : Nat} {z : ResultSet}
    (ok : advanceTo w c h d = .ok z) : z.Ok a ws h d := by
  unfold advanceTo at ok
  by_cases back : d < c.depth
  · rw [if_pos back] at ok; contradiction
  · rw [if_neg back] at ok
    have le := Nat.le_of_not_lt back
    cases ok
    exact ⟨rfl,rfl,rfl,search_depth w c h le,search_future w c h le,
      fun k => search_iff w c h k le⟩

def beginAt (w : Worker α) (a : Audience) (ws : List String) (h : String) (d : Nat) :=
  advanceTo w (initial a ws) h d

private def unpackViews (a : Audience) (h : String) : Result (List Json) := do
  let j ← Json.parse h
  match a with
  | .team => return (← j.getArr?).toList
  | _ => return [j]

/-- 只作为协议续算的输入检查，所有剪枝定理均不依赖此检查。 -/
private def appendCheck (a : Audience) (old new : String) : Result Unit := do
  let before ← unpackViews a old
  let after ← unpackViews a new
  if before.length != after.length then throw "观察席位数不符"
  for x in before, y in after do
    if (← x.getObjVal? "initial").compress != (← y.getObjVal? "initial").compress then
      throw "初见已改变，请重新开始"
    let xs ← x.getObjValAs? (List Observation.Message) "messages"
    let ys ← y.getObjValAs? (List Observation.Message) "messages"
    unless xs.isPrefixOf ys do throw "过去的消息已改变，请重新开始"

def resumeAt (w : Worker α) (s : Saved) (a : Audience) (h : String) (d : Nat) :
    Result ResultSet := do
  if a ≠ s.audience then throw "续算不能改变观察视角"
  appendCheck a s.history h
  advanceTo w s.cache h d

theorem begin_ok {w : Worker α} {h : String} {d : Nat} {z : ResultSet}
    (ok : beginAt w a ws h d = .ok z) : z.Ok a ws h d := advanceTo_iff ok

theorem resume_ok {w : Worker α} {s : Saved} {h : String} {d : Nat} {z : ResultSet}
    (ok : resumeAt w s a h d = .ok z) : z.Ok a s.starts h d := by
  unfold resumeAt at ok
  by_cases ea : a = s.audience
  · subst a
    simp only [ne_eq,not_true_eq_false,if_false] at ok
    cases he : appendCheck s.audience s.history h with
    | error => rw [he] at ok; contradiction
    | ok u => rw [he] at ok; exact advanceTo_iff (w := w) (c := s.cache) ok
  · rw [if_pos ea] at ok; contradiction

end HistoryRules
