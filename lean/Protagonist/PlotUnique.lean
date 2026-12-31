import Protagonist.PlotExclusive

/-! 一次原始发动提交至多使一处版图密上升，故公开各区排序不会制造第二次用量。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

theorem one_offer {s env out z y label stamp plus tail d}
    (scope : Rule.Ledger.Scope s.now) (ok : z ∈ boardNames) (also : y ∈ boardNames)
    (first : Adds z plus) (second : Adds y plus)
    (day : s.now.lookup "day" = some (.n d))
    (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (run : eval actLib s env Round.powersTable = .ok out)
    (seen : Has (.pair label (.pair stamp (.pair plus tail))) out) :
    z = y := by
  rw [table_parts] at run
  rcases Agree.from_cat run seen with ⟨_,a,m⟩|⟨_,b,h⟩
  · have guard := (clean a m).1
    rw [no,eval.eq_4,at_five_table phase] at guard
    simp [Bind.bind,Except.bind,Unary.apply] at guard
  rcases Agree.from_cat b h with ⟨_,c,m⟩|⟨_,r,h⟩
  · obtain ⟨_,_,_,_,_,_,body,m⟩ := flat_member c m
    unfold byRule at body
    rw [Death.eval_cond (at_five_table phase),if_pos rfl] at body
    obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member body m
    have value := (act_entry (Agree.one_run (clean one found).2 found)).2
    exact (V.key.inj (Except.ok.inj ((adds_at first value).symm.trans (adds_at second value)))).2
  rcases Agree.from_cat r h with ⟨_,a,m⟩|⟨_,f,h⟩
  · obtain ⟨_,x,w,_,liv,inside,powers,mem⟩ := flat_member a m
    have link : Rule.Ledger.LiveLink actLib := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨card,_,rfl⟩ := scope.crew.listed _ (Rule.Ledger.in_play link scope liv inside)
    obtain ⟨_,zone,u,_,_,_,item,h⟩ := flat_member powers mem
    rw [Death.eval_cond (at_five_table phase),if_pos rfl] at item
    have p := (actor_site (env:=env) (u:=u) (w:=w) (a:=card) (origin:=zone)
      ok first day phase item h).1
    have q := (actor_site (env:=env) (u:=u) (w:=w) (a:=card) (origin:=zone)
      also second day phase item h).1
    exact (V.key.inj (p.symm.trans q)).2
  · exact False.elim (Rule.Ledger.Power.void f h)

theorem Rises.unique {c first s t l z y d}
    (h : Rises s t z) (other : Rises s t y) (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first) (reach : Reach Round.program first s)
    (edge : step Round.program s l = .ok t) (fs : FSCore s.now) (phase : fifthPhase s)
    (day : s.now.lookup "day" = some (.n d)) (ok : z ∈ boardNames) (also : y ∈ boardNames) :
    z = y := by
  have pc := h.exclusive verified init reach edge fs phase ok
  obtain ⟨_,_,_,_,e⟩ := transit verified init reach edge
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨_,rd,pos⟩ := h.pending e full pc
  obtain ⟨_,r,more⟩ := other.pending e full pc
  rw [rd] at r
  cases r
  obtain ⟨u,_,_,prev,arrive,atFive,_⟩ := pending_issued verified init reach pc fs.1 day phase ok rd pos
  obtain ⟨_,_,_,_,_,run,m⟩ := given_add verified (Invariant.reachable_layout init prev).1
    atFive (by decide) arrive pc rd
  have scope := Rule.Ledger.active_scope init prev (Position.reachable_position init prev)
  have actual : Rule.Ledger.Scope (view 0 u).now :=
    scope.same (window (t:=seqT castT) (by decide +kernel))
      (window (t:=seqT locT) (by decide +kernel))
      (window (t:=seqT cardT) (by decide +kernel))
  obtain ⟨n,_,_,_,before⟩ := transit verified init prev arrive
  have safe : Round.program.nodes.all (fun n =>
      n.key != "五任意" || stableField n "day") = true := by decide +kernel
  have fixed := List.all_eq_true.mp safe _ before.mem
  simp only [same_pc (before.pc.symm.trans atFive),bne_self_eq_false,Bool.false_or] at fixed
  exact one_offer actual ok also pos more
    ((window (t:=.nat) (by decide +kernel)).trans ((before.unchanged fixed).symm.trans day))
    ((window (t:=Casting.textT) (by decide +kernel)).trans (at_five verified init prev atFive)) run m

end Joint.Plot
