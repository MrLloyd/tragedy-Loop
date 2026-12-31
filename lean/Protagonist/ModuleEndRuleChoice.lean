import Protagonist.ModuleEndAlternate

/-! WM.R11 的公开门槛与正式复原的门槛一致。仅 WM 改主线，WM 的
    G5.复槽保留旧槽，因而对轮初盘读到的值可以用于 G9.轮末依据。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {v : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}

def guardSwitch := both (owns "WM.R11") (le (.n 2) Stock.meter)
def chosenRule := E.cond guardSwitch (ex "y2") (.lit (.null ruleT))
def restoreGauge := pureDef "G5.复槽" (.opt .nat) (.cond (moduleIs "WM") (f "meter") initialMeter)
def lockedRule (p : Structure) (b : Panel) := p.x.contains "WM.R11" && 2 ≤ b.meter

theorem restore_link : locate restoreGauge.key Round.program.library =
    some (restoreGauge,Event.Evidence.suffix Round.program.library restoreGauge.key) := rfl

theorem alternate_wm (sides : Sides r.m g.p) (yes : "WM.R11" ∈ g.p.x) :
    r.m = "WM" := by
  let shape : V → Bool := fun
    | .pair (.key "模组" m) (.pair (.key "规则" key) _) => key != "WM.R11" || m == "WM"
    | _ => true
  have all : (Rule.Progress.items Constants.rules).all shape = true := by decide +kernel
  obtain ⟨_,mem⟩ := sides.other _ yes
  exact beq_iff_eq.mp (show (r.m == "WM") = true from List.all_eq_true.mp all _ mem)

theorem reset_rule : Round.program.nodes.all (fun n =>
    n.key != "复原" || (Agree.containsWrite n.effect.pre "roundRule" chosenRule &&
      Agree.containsWrite n.effect.pre "meter" (expr "G5.复槽") &&
      !(n.effect.patch.map Prod.fst).contains "meter" &&
      !(n.effect.patch.map Prod.fst).contains "roundRule")) := by decide +kernel

theorem StartRound.During.reset_at (h : During root a t s u pre b tail xs)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    ∃ env val, eval Round.program.library (Source.view (snapshot s)) env chosenRule = .ok val ∧
      u.now.lookup "roundRule" = some val ∧
      (r.m = "WM" → u.now.lookup "meter" = s.now.lookup "meter") := by
  obtain ⟨_,n,_,_,_,_,leg,_⟩ := h.step.used init.1 h.prev
  have key := same_pc (leg.pc.symm.trans h.beginAt)
  have ok := List.all_eq_true.mp reset_rule _ leg.mem
  simp only [key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem] at ok
  obtain ⟨env,val,read,found⟩ := Event.Evidence.pre_lookup leg.run (Agree.containsWrite_mem ok.1.1.1) (by simpa using ok.2)
  rw [Source.actual_view leg.mem] at read
  refine ⟨_,_,read,found,?_⟩
  intro mode
  obtain ⟨_,_,run,hold⟩ := Event.Evidence.pre_lookup leg.run (Agree.containsWrite_mem ok.1.1.2) (by simpa using ok.1.2)
  rw [Source.actual_view leg.mem] at run
  obtain ⟨_,_,restore⟩ := Event.Bound.call_result restore_link run
  have state : (Source.view (snapshot s)).now.lookup "m" = some (.key "模组" r.m) :=
    (visible_lookup (show grant Round.program.schema 310 .now "m" = some scopeT from rfl) _).trans
      (configured dec init h.prev (k:="m") (by decide))
  rw [mode] at state
  obtain ⟨v,meter,_⟩ := (Invariant.reachable_layout init.1 h.prev).1.1 "meter" _ rfl
  have auth : (Source.view (snapshot s)).now.lookup "meter" = some v :=
    (visible_lookup (by rfl) _).trans meter
  have yes (lib env) : eval lib (Source.view (snapshot s)) env (moduleIs "WM") = .ok (.b true) := by
    rw [moduleIs,E.eq,eval.eq_5,field_now state,E.key,eval.eq_1]
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]
  unfold restoreGauge pureDef at restore
  dsimp only at restore
  rw [Death.eval_cond (yes _ _),if_pos rfl,field_now auth] at restore
  cases restore
  exact hold.trans meter.symm

theorem StartRound.During.guard (h : During root a t s u pre b tail xs)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who)
    (same : r.m = "WM" → u.now.lookup "meter" = s.now.lookup "meter") (env : Row) :
    eval Round.program.library (Source.view (snapshot s)) env guardSwitch =
      .ok (.b (lockedRule g.p (Received u a))) := by
  have read : (Source.view (snapshot s)).now.lookup "x" =
      some (.many .seq ruleT (g.p.x.map (V.key "规则"))) :=
    (visible_lookup (show grant Round.program.schema 310 .now "x" = some (seqT ruleT) from rfl) _).trans
      (configured dec init h.prev (k:="x") (by decide))
  rw [guardSwitch,both,Death.eval_cond (owns_value read _),lockedRule]
  cases test : g.p.x.contains "WM.R11" with
  | false => rw [if_neg (by decide),Bool.false_and,E.b,eval.eq_1];rfl
  | true =>
    rw [if_pos rfl,Bool.true_and]
    have active := alternate_wm (g := g) (sides_actual dec init) (List.contains_iff_mem.mp test)
    obtain ⟨_,edge⟩ := h.step.real
    have post := Supplies.reachable init.1 (.extend h.prev edge) seat (intact_origin dec init)
    obtain ⟨val,look,typed⟩ := (Invariant.reachable_layout init.1 h.prev).1.1 "meter" _ rfl
    have seen : (Source.view (snapshot s)).now.lookup "meter" = some val :=
      (visible_lookup (by rfl) _).trans look
    apply enough
    rw [post.meter,gauge,same active]
    change s.now.lookup "meter" = _ at look
    rw [look]
    rcases typed_opt typed with rfl|⟨_,rfl,ty⟩
    · rw [Stock.meter,Casting.get,eval.eq_5,field_now seen,E.n,eval.eq_1];rfl
    · obtain ⟨n,rfl⟩ := typed_nat ty
      rw [Stock.meter,Casting.get,eval.eq_5,field_now seen,E.n,eval.eq_1];rfl

end Joint.ModuleSupport.Delta
