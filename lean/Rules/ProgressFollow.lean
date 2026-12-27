import Rules.ProgressFollowExpr
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

def followKeys := ["方向提交","五提交","任意提交","友好提交","七提交","七提交/2","七提交/3",
    "七提交/4","七提交/5","七提交/6"]

def followForm : Offer → Bool
  | .select who (.fold name accName src (.lit (.many .seq _ []))
      (.bin .append (.var prior) (.un (.one .seq) _))) =>
    strong who && accName == "累计." ++ name && prior == "累计." ++ name &&
      sameE src Round.following
  | _ => false

def noDecision : Offer → Bool
  | .auto => true
  | _ => false

theorem noDecision_auto {o} (h : noDecision o = true) : o = .auto := by
  cases o <;> first | rfl | contradiction

def followsAt (k : String) : Bool :=
  match Round.program.nodes.filter (·.key == k) with
  | [a,b] => a.point == b.point &&
    grant Round.program.schema a.point .now "moves" == some (.many .seq locT) &&
    sameE a.guard (Round.following.size.eq (.n 1)) &&
    sameE b.guard (lt (.n 1) Round.following.size) &&
    noDecision a.offer && followForm b.offer && direct a.effect.exits && direct b.effect.exits
  | _ => false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem followers : followKeys.all followsAt = true := by decide +kernel

theorem follow_menu {p s n}
    (ok : followForm n.offer = true)
    (pos : Positive p.library (restrict p.schema n.point (snapshot s)) Round.following) :
    Usable p s n := by
  unfold followForm at ok
  split at ok
  · rename_i who name accum src t prior body eq
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨people,rfl⟩,rfl⟩,h⟩ := ok
    rw [sameE_eq h] at eq
    exact usable_select eq (strong_usable people)
      (positive_collect (name := name) (t := t) (body := body) pos)
  · contradiction

theorem guard_follows {p s k a b} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s))
    (rows : p.nodes.filter (·.key == k) = [a,b])
    (point : a.point = b.point)
    (first : a.guard = Round.following.size.eq (.n 1))
    (next : b.guard = lt (.n 1) Round.following.size)
    (pos : ∀ kind t, eval p.library (restrict p.schema a.point (snapshot s)) []
      Round.following ≠ .ok (.many kind t [])) :
    Decided p s k := by
  have mem : a ∈ p.nodes := (List.mem_filter.mp (show a ∈ p.nodes.filter (·.key == k)
    from by rw [rows]; simp)).1
  obtain ⟨_,checked⟩ := verify_checked verified mem
  have evaluated := checked_eval checked full (vacuous []) checked.guard
  rw [first] at evaluated
  obtain ⟨kind,t,xs,value⟩ := measured evaluated
  have nonempty : xs ≠ [] := by
    intro eq
    subst xs
    exact pos _ _ value
  unfold Decided guards
  simp only [rows,List.filter_cons,List.filter_nil,← point,first,next]
  by_cases single : xs.length = 1
  · refine ⟨a,?_⟩
    simp [E.eq,E.size,E.n,lt,eval.eq_1,eval.eq_4,eval.eq_5,value,Unary.apply,Binary.apply,yes,
      Bind.bind,Except.bind,Pure.pure,Except.pure,single]
  · have larger : 1 < xs.length := by
      have := List.length_pos_iff.mpr nonempty
      omega
    refine ⟨b,?_⟩
    simp [E.eq,E.size,E.n,lt,eval.eq_1,eval.eq_4,eval.eq_5,value,Unary.apply,Binary.apply,yes,
      Bind.bind,Except.bind,Pure.pure,Except.pure,single,larger]

theorem reachable_follow {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k) (keys : k ∈ followKeys)
    (moves : Agreed s) : Safety.Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  have shape := List.all_eq_true.mp followers k keys
  unfold followsAt at shape
  split at shape
  · rename_i a b rows
    simp only [Bool.and_eq_true,beq_iff_eq] at shape
    obtain ⟨⟨⟨⟨⟨⟨⟨pt,grant⟩,g1⟩,g2⟩,automatic⟩,menu⟩,d1⟩,d2⟩ := shape
    have pos := real_follow verified full grant moves
    have one := guard_follows verified full rows pt (sameE_eq g1) (sameE_eq g2) pos
    have known : ∀ n, n.key = k → Active Round.program s n → n = a ∨ n = b := by
      intro n eq hit
      have seen : n ∈ Round.program.nodes.filter (·.key == k) :=
        List.mem_filter.mpr ⟨hit.1,beq_iff_eq.mpr eq⟩
      rw [rows] at seen
      simpa using seen
    apply by_node verified full pc one
    · intro n eq hit
      rcases known n eq hit with rfl|rfl
      · exact usable_auto (noDecision_auto automatic)
      · apply follow_menu menu
        rw [← pt]
        exact pos .seq
    · intro n eq hit
      rcases known n eq hit with rfl|rfl
      · exact direct_connections verified full hit.1 d1
      · exact direct_connections verified full hit.1 d2
  · cases shape

end Rule.Deal.Evidence
