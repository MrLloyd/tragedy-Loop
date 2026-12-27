import Finite.Eval
import Calculus.Book

namespace Rule.Retry

def encodeIntent (k : Ty) (i : Intent) : V := .pair (.b i.onlyRaise) (opt k i.request)

/-- 原始前缀必须逐边投影。该命题没有把是否已拒绝作为前提。 -/
structure Projection (s : Snapshot) (k t : Ty) (m : String) (p : Point) (h : List Record) : Prop where
  scope : readAt s .now "m" = .ok (.key "模组" m)
  current : readAt s .now "当前条件" = .ok (point p)
  records : readAt s .past "历史条件及拒绝" = .ok (.many .seq (rowTy k t) (h.map (row k)))

private theorem eq_module (m : String) :
    (V.key "模组" m == V.key "模组" "WM") = (m == "WM") := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem review_eval {s : Snapshot} {k t : Ty} {m : String} {p : Point} {h : List Record}
    (hp : Projection s k t m p h) (i : Intent) :
    eval [formula k t] s [("选择", encodeIntent k i)] (review k t).body =
      .ok (.b (keep ⟨m == "WM",p⟩ h i)) := by
  simp only [review, E.eq, E.key, E.pair, eval, hp.scope, hp.current, hp.records]
  rw [← eq_module m]
  exact eval_allow [] s k t ⟨V.key "模组" m == V.key "模组" "WM",p⟩ i h

private theorem ok_bind {α β : Type} (v : α) (f : α → Except String β) :
    (Except.ok v >>= f) = f v := rfl

theorem query_keep (stage : Nat) (s : Snapshot) (k t : Ty) (m : String)
    (p : Point) (h : List Record) (i : Intent)
    (hp : Projection (restrict (policySchema stage k t) stage s) k t m p h)
    (hc : check (policySchema stage k t) stage (policy k t) = .ok ())
    (hv : (encodeIntent k i).valid)
    (ht : (encodeIntent k i).ty = .pair .bit (.opt k)) :
    query (policySchema stage k t) stage (policy k t) s (review k t).key (encodeIntent k i) =
      .ok (.b (keep ⟨m == "WM",p⟩ h i)) := by
  unfold query
  rw [hc]
  have hi : (! (encodeIntent k i).valid || (encodeIntent k i).ty != (review k t).input) = false := by
    simp [hv, ht, review]
  have ev := review_eval hp i
  revert hi ev
  generalize (encodeIntent k i) = arg
  intro hi ev
  change eval _ _ [((review k t).arg,arg)] _ = _ at ev
  simp only [policy, locate, beq_self_eq_true, if_true, need, ok_bind, hi, ev, Bool.false_eq_true, if_false]
  simp [V.valid, V.ty, review]
  rfl

theorem query_exact (stage : Nat) (s : Snapshot) (k t : Ty) (m : String)
    (p : Point) (h : List Record) (i : Intent)
    (hp : Projection (restrict (policySchema stage k t) stage s) k t m p h)
    (hc : check (policySchema stage k t) stage (policy k t) = .ok ())
    (hv : (encodeIntent k i).valid)
    (ht : (encodeIntent k i).ty = .pair .bit (.opt k)) :
    query (policySchema stage k t) stage (policy k t) s (review k t).key (encodeIntent k i) =
      .ok (.b true) ↔ ¬excluded ⟨m == "WM",p⟩ h i := by
  rw [query_keep stage s k t m p h i hp hc hv ht]
  simp [keep_iff]

end Rule.Retry
