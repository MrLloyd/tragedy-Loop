import Rules.ProgressTransit

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def loopN (s : State) := Invariant.nat s.now "loop"
def loopsN (s : State) := Invariant.nat s.now "loops"
def dayN (s : State) := Invariant.nat s.now "day"
def daysN (s : State) := Invariant.nat s.now "days"

theorem read_nat {s : State} {key pt} (covered : Complete Round.program.schema (snapshot s))
    (h : grant Round.program.schema pt .now key = some .nat) :
    s.now.lookup key = some (.n (Invariant.nat s.now key)) := by
  obtain ⟨_,e,t⟩ := state_read covered h
  obtain ⟨n,rfl⟩ := typed_nat t
  simp only [Invariant.nat,e]

theorem positive_limits {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : 0 < loopsN s ∧ 0 < daysN s := by
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨r,legal,valid⟩ := parsed init
  have check := checked_test (k := "F2.日轮") (f := "轮日")
    (x := both (lt (.n 0) (f "loops")) (lt (.n 0) (f "days"))) valid
    (List.mem_iff_getElem?.mpr ⟨6,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩
  have eq1 := (immutable_view (k := "loops") (t := .nat) init legal reach (by decide) (by decide)).trans
    (read_nat (pt := 0) full (by decide +kernel))
  have eq2 := (immutable_view (k := "days") (t := .nat) init legal reach (by decide) (by decide)).trans
    (read_nat (pt := 0) full (by decide +kernel))
  have limits := checked_both check
  simpa [lt,E.n,eval.eq_5,eval.eq_1,field_now eq1,field_now eq2,Bind.bind,Except.bind,Binary.apply,
    Pure.pure,Except.pure] using limits

theorem limit_fixed {s t l} (edge : step Round.program s l = .ok t) :
    loopsN t = loopsN s ∧ daysN t = daysN s := by
  have a := Invariant.write_locked (p := Round.program)
    (Invariant.no_config_write _ _ "loops" (by decide)) edge
  have b := Invariant.write_locked (p := Round.program)
    (Invariant.no_config_write _ _ "days" (by decide)) edge
  simp only [loopsN,daysN,Invariant.nat,a,b,and_self]

theorem unpair_eval {lib s env x y out}
    (e : eval lib s env (x.pair y) = .ok out) :
    ∃ u v, eval lib s env x = .ok u ∧ eval lib s env y = .ok v ∧ out = .pair u v := by
  rw [E.pair,eval.eq_5] at e
  obtain ⟨u,a,e⟩ := ok_bind e
  obtain ⟨v,b,e⟩ := ok_bind e
  cases e
  exact ⟨_,_,a,b,rfl⟩

theorem next_has_time {s env now limit}
    (old : s.now.lookup "loop" = some (.n now))
    (last : s.now.lookup "loops" = some (.n limit))
    (guard : eval Round.program.library s env Round.isNext = .ok (.b true)) : now < limit := by
  obtain ⟨_,q,v⟩ := equal_values guard
  rw [txt,E.key,eval.eq_1] at v
  cases v
  obtain ⟨x,rest,input,run⟩ := split_body q
  obtain ⟨_,_,_,i1,rfl⟩ := unpair_eval input
  obtain ⟨_,_,_,i2,rfl⟩ := unpair_eval i1
  obtain ⟨_,_,_,i3,rfl⟩ := unpair_eval i2
  obtain ⟨_,_,difference,_,rfl⟩ := unpair_eval i3
  simp [sub,eval.eq_5,field_now old,field_now last,Bind.bind,Except.bind,Binary.apply] at difference
  cases difference
  rcases or_cond run with ⟨_,a⟩|⟨_,a⟩
  · rcases or_cond a with ⟨continued,_⟩|⟨_,r⟩
    · rw [eval.eq_5] at continued
      obtain ⟨x,positive,extra⟩ := ok_bind continued
      obtain ⟨y,_,joined⟩ := ok_bind extra
      cases x <;> try contradiction
      cases y <;> try contradiction
      rw [Binary.apply] at joined
      have left := (Bool.and_eq_true_iff.mp (V.b.inj (Except.ok.inj joined))).1
      rw [left] at positive
      simp [lt,E.n,v,E.first,E.second,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,Bind.bind,Except.bind,
        Unary.apply,Binary.apply,Pure.pure,Except.pure,need,List.lookup_cons] at positive
      omega
    · rcases or_cond r with ⟨_,c⟩|⟨_,c⟩ <;> simp [txt,E.key,eval.eq_1,Pure.pure,Except.pure] at c
  · simp [txt,E.key,eval.eq_1,Pure.pure,Except.pure] at a

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem time_links :
    Linked Round.program.library "G5.下一轮" "_单位" (inc (f "loop")) ∧
    Linked Round.program.library "G5.下一日" "_单位" (inc (f "day")) ∧
    Linked Round.program.library "G5.置一" "_单位" (.n 1) :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem read_inc {lib k key s n} (h : Linked lib k "_单位" (inc (f key)))
    (observed : s.now.lookup key = some (.n n)) (env) :
    eval lib s env (expr k) = .ok (.n (n+1)) := by
  rw [unit_call h,inc,eval.eq_5,field_now observed,E.n,eval.eq_1]; rfl

end Rule.Progress
