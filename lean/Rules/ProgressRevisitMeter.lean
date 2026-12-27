import Rules.ProgressRevisitRows

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


def Changed (s t : State) :=
  (s.now.lookup "m" = some (.key "模组" "WM") ∧
    ∃ n, s.now.lookup "meter" = some (.just (.n n)) ∧ t.now.lookup "meter" = some (.just (.n (n+1)))) ∨
  (s.now.lookup "m" ≠ some (.key "模组" "WM") ∧ t.now.lookup "meter" = s.now.lookup "meter")

theorem visible201 (s : State) {k} (ok : k ∈ ["m","phase","meter","activeUse"]) :
    (atPoint s 201).now.lookup k = s.now.lookup k := by
  have g : ["m","phase","meter","activeUse"].all (fun a => (grant program.schema 201 .now a).isSome) :=
    by decide +kernel
  obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp g k ok)
  exact visible_lookup yes _

theorem refusal_paid {s t : State} (refusal : Rejected s t) (wm : Meter.HasMeter s)
    (full : Complete program.schema (snapshot s)) : Changed s t := by
  obtain ⟨env,val,h,look⟩ := refusal.paid
  obtain ⟨m,r,_⟩ := Rule.Progress.state_read (s := s) (key := "m") (pt := 201) (t := scopeT)
    full (by decide +kernel)
  have test : eval program.library (atPoint s 201) env (moduleIs "WM") =
      .ok (.b (m == .key "模组" "WM")) := by
    rw [moduleIs,E.eq,eval.eq_5,field_now ((visible201 s (by decide)).trans r),E.key,eval.eq_1]; rfl
  rw [refusalMeter,Death.eval_cond test] at h
  by_cases e : m = .key "模组" "WM"
  · subst m
    obtain ⟨v,present⟩ := wm r
    obtain ⟨_,read,ty⟩ := Rule.Progress.state_read (s := s) (key := "meter") (pt := 201)
      (t := .opt .nat) full (by decide +kernel)
    rw [present] at read
    cases read
    rcases typed_opt ty with bad|⟨_,eq,ok⟩
    · cases bad
    cases eq
    obtain ⟨n,rfl⟩ := typed_nat ok
    left
    refine ⟨r,n,present,?_⟩
    have here := (visible201 s (k := "meter") (by decide)).trans present
    simp only [beq_self_eq_true,if_true,increaseMeter,Stock.mapMeter,Casting.present,Stock.meter,
      inc,Casting.get,E.n,eval.eq_1,eval.eq_5,eval.eq_6,eval.eq_4,field_now here,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply] at h
    cases h
    exact look
  · simp only [show (m == V.key "模组" "WM") = false by simp [e],Bool.false_eq_true,if_false,
      f,eval.eq_3,readAt,visible201 s (k := "meter") (by decide)] at h
    exact .inr ⟨by simpa [r] using e,look.trans (need_hit h).symm⟩

theorem visible200 (s : State) {k} (ok : k ∈ menuFields) :
    (atPoint s 200).now.lookup k = s.now.lookup k := by
  have g : menuFields.all (fun a => (grant program.schema 200 .now a).isSome) := by decide +kernel
  obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp g k ok)
  exact visible_lookup yes _

theorem current_visible {s t : State}
    (eq : ∀ k ∈ menuFields, s.now.lookup k = t.now.lookup k) :
    EqualOn (atPoint s 200) (atPoint t 200) menuFields := by
  intro k mem
  rw [visible200 _ mem,visible200 _ mem,eq _ mem]

theorem changed_menu {s t : State} (paid : Changed s t)
    (eq : ∀ k ∈ menuFields, s.now.lookup k = t.now.lookup k) :
    ReadSame (atPoint s 200) (atPoint t 200) (present (f "meter")) ∧
    ReadSame (atPoint s 200) (atPoint t 200) opposite := by
  have a := Log.now_lookup s (k := "meter") (by decide)
  have b := Log.now_lookup t (k := "meter") (by decide)
  have m := visible200 s (k := "m") (by decide)
  have p := (visible200 t (k := "m") (by decide)).trans (eq "m" (by decide)).symm
  rcases paid with ⟨wm,n,u,v⟩ | ⟨_,same⟩
  · constructor
    · intro env
      rw [present,eval.eq_4,eval.eq_4,field_now (a.trans u),field_now (b.trans v)]
      rfl
    · intro env
      rw [opposite,eval.eq_6,eval.eq_6,moduleIs,E.eq,eval.eq_5,eval.eq_5,field_now (m.trans wm),
        field_now (p.trans wm)]
      have ne : (V.key "模组" "WM" == V.key "模组" "AHR") = false := by simp
      simp only [E.key,E.b,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,ne,Bool.false_eq_true,if_false]
  · constructor <;> intro env <;>
      simp only [opposite,present,moduleIs,inner,Casting.get,E.eq,E.key,E.n,E.b,f,eval.eq_1,eval.eq_6,eval.eq_5,eval.eq_4,
        eval.eq_3,readAt,a,b,same,m,p]

theorem changed_read {s t : State} (paid : Changed s t)
    (eq : ∀ k ∈ menuFields, s.now.lookup k = t.now.lookup k)
    {x p q old fresh} (left : Witness (atPoint s 200) x p old) (right : Witness (atPoint t 200) x q fresh) :
    fresh.c.wm = old.c.wm ∧ fresh.c.now.ex = (Retry.afterRefusal old.c).now.ex := by
  have a := left.wm []
  have b := right.wm []
  have l := left.slot []
  have r := right.slot []
  simp only [moduleIs,E.eq,E.key,eval.eq_5,eval.eq_1,f,eval.eq_3,readAt,
    visible200 _ (k := "m") (by decide),← eq "m" (by decide)] at a b
  simp only [Stock.meter,Casting.get,E.n,eval.eq_5,eval.eq_1,f,eval.eq_3,readAt,
    Log.now_lookup _ (k := "meter") (by decide)] at l r
  refine ⟨V.b.inj (Except.ok.inj (b.symm.trans a)),?_⟩
  rcases paid with ⟨wm,n,u,v⟩ | ⟨no,same⟩
  · rw [wm] at a
    rw [u] at l
    rw [v] at r
    have flag : old.c.wm = true := by simpa using (V.b.inj (Except.ok.inj a)).symm
    have oldEx : old.c.now.ex = n := (V.n.inj (Except.ok.inj l)).symm
    have freshEx : fresh.c.now.ex = n+1 := (V.n.inj (Except.ok.inj r)).symm
    simp [Retry.afterRefusal,flag,oldEx,freshEx]
  · rw [same] at r
    have keep : fresh.c.now.ex = old.c.now.ex := V.n.inj (Except.ok.inj (r.symm.trans l))
    have flag : old.c.wm = false := by
      cases read : s.now.lookup "m" with
      | none => rw [read] at a; cases a
      | some m =>
        rw [read] at no a
        have ne : (m == V.key "模组" "WM") = false := by simpa using no
        have truth : (m == V.key "模组" "WM") = old.c.wm := V.b.inj (Except.ok.inj a)
        exact truth.symm.trans ne
    simp [Retry.afterRefusal,flag,keep]

end Rule.Friendly.Evidence.Gift
