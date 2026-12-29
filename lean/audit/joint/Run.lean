import Protagonist.Projection
open Joint Lean
/-! 固定实际批量循环的签名，不以替换后的测试队列代替。 -/
example (s : Session) (hs : s.Covered) (x : Hit) :
    (x ∈ s.saved ∨ ∃ i ≥ s.turn / 3, ∃ xs, universal s.plan.q (diagonal i) = .ok xs ∧ x ∈ xs) ↔
      ValidHit s.plan.q x := Session.pending_iff hs x

example (s : Session) (a b : Nat) :
    s.advance (a+b) = (s.advance a).bind (fun t => t.advance b) := Session.advance_add s a b

example (s : Session) (ready : s.reason = none) (n : Nat) :
    (s.run n).map Prod.fst = s.advance n := Session.run_steps ready n

#print axioms Joint.Session.start_covered
#print axioms Joint.Session.append_covered
#print axioms Joint.Session.record_covered
#print axioms Joint.Session.pending_iff
#print axioms Joint.Session.advance_ok
#print axioms Joint.Session.advance_add
#print axioms Joint.Session.run_steps
#print axioms Joint.Session.run_covered
#print axioms Joint.Session.page_eventually
#print axioms Joint.Session.eventual_hit
#print axioms Joint.Session.history_union_iff
#print axioms Joint.Session.mem_keys
#print axioms Joint.Session.key_union_iff

/-- 各席的 F4 公开头使用同一值。冲突会话不在 Covered 范围内。 -/
def WholeHistory (q : Query) (w : String) (r : List Rule.Machine.Label) :=
  (∀ h ∈ q.headers, h = q.header) ∧ OriginalHistory q w r

theorem whole_history_iff {s : Session} (ok : s.Covered)
    (headers : ∀ h ∈ s.plan.q.headers, h = s.plan.q.header) (w : String) (r : List Rule.Machine.Label) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧ ∃ x ∈ t.saved, x.writing = w ∧ x.path = r) ↔
      WholeHistory s.plan.q w r := by
  rw [per_history ok,WholeHistory,and_iff_right headers]

theorem different_headers {q : Query} {h : Header} (mem : h ∈ q.headers) (diff : h ≠ q.header)
    (w : String) (r : List Rule.Machine.Label) : ¬ WholeHistory q w r :=
  fun witness => diff (witness.1 _ mem)

#print axioms whole_history_iff
#print axioms different_headers
