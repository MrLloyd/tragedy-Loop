import Protagonist.ModuleRoundOpening
import Protagonist.ModuleIncidentMeter
import Protagonist.ModuleEndAlternate

/-! 轮初 MC.R12 读取复原前的上轮槽。触发时当前槽必存在，增量恰为一。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}


theorem still_old : program.nodes.all fun n =>
    !["复原","轮初强制"].contains n.key || history.all (stableField n) := by decide +kernel

theorem Passed.preserves_old (init : Flow.beginGame program extra j = .ok root)
    (act : Passed root s u k) (key : k ∈ ["复原","轮初强制"]) :
    ∀ name ∈ history, u.now.lookup name = s.now.lookup name := by
  obtain ⟨_,_,_,_,_,leg,same⟩ := act.leg init
  have check := List.all_eq_true.mp still_old _ leg.mem
  rw [same,List.contains_iff_mem.mpr key,Bool.not_true,Bool.false_or] at check
  exact fun _ m => leg.unchanged (List.all_eq_true.mp check _ m)

theorem open_access : history.all (fun k => (grant program.schema 310 .now k).isSome) := by
  decide +kernel

theorem sheet_prior (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (b : Sheet root s u a e) (step : y = u ∨ Passed root u y "轮初强制") :
    Prev e.start.prior e.start.post.cycle (Rule.Source.view (snapshot y)) := by
  rw [b.face.before,b.cycle]
  apply previous init safe b.reset.1 b.pc b.seat
  intro k m
  obtain ⟨_,vis⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp open_access k m)
  refine (visible_lookup vis _).trans (Eq.trans ?_ (b.reset.preserves_old init (by decide) k m))
  rcases step with rfl|act
  · rfl
  · exact act.preserves_old init (by decide) k m

def liftMC (g : Input) (e : Section) :=
  1 < e.start.post.cycle && g.p.x.contains "MC.R12" && e.start.prior.meter ≤ 2

theorem mc_eval (field : snap.now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则"))))
    (prior : Prev e.start.prior e.start.post.cycle snap) :
    eval lib snap env mcBegin = .ok (.b (liftMC g e)) := by
  rw [mcBegin,every,List.foldr_cons,List.foldr_cons,both,eval_cond (owns_value field _),liftMC]
  cases on : g.p.x.contains "MC.R12" with
  | false => simp only [Bool.false_eq_true,if_false,E.b,eval.eq_1,Bool.and_false,Bool.false_and];rfl
  | true =>
    rw [if_pos rfl,both,eval_cond (field_now prior.flag)]
    by_cases prev : 1 < e.start.post.cycle
    · obtain ⟨_,view⟩ := prior.later prev
      simp only [decide_eq_true prev,if_true,Bool.true_and,List.foldr_cons,List.foldr_nil]
      have check : eval lib snap env (le (Casting.get (f "prevMeter") (.n 0)) (.n 2)) =
          .ok (.b (decide (e.start.prior.meter ≤ 2))) := by
        rw [le,eval_at_bin _ (view.gauge _ _) (show eval lib snap env (.n 2) = .ok (.n 2) by
          rw [E.n,eval.eq_1];rfl)]
        rfl
      simpa using and_eval check true_eval
    · simp only [decide_eq_false prev,Bool.false_eq_true,if_false,E.b,eval.eq_1,Bool.false_and];rfl

theorem mc_module (sides : Sides z.m g.p) (yes : "MC.R12" ∈ g.p.x) : z.m = "MC" := by
  let shape : V → Bool := fun
    | .pair (.key "模组" m) (.pair (.key "规则" key) _) => key != "MC.R12" || m == "MC"
    | _ => true
  have all : (Rule.Progress.items Constants.rules).all shape = true := by decide +kernel
  obtain ⟨_,mem⟩ := sides.other _ yes
  exact beq_iff_eq.mp (show (z.m == "MC") = true from List.all_eq_true.mp all _ mem)


def liftTerm := E.cond mcBegin (Dusk.up (.n 1)) (f "meter")

theorem lifts : program.nodes.all fun n =>
    n.key != "轮初提交" || singleWrite n "meter" liftTerm := by decide +kernel

theorem meter_exact (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) (first : Passed root u y "轮初强制")
    (second : Passed root y w "轮初提交") (later : Remainder root w x a) :
    (Received x a).meter = e.start.post.meter + if liftMC g e then 1 else 0 := by
  have safe := intact_origin dec init
  have start := (Supplies.reachable init.1 first.1 b.seat safe).meter
  have path : Reach program root x := by
    obtain ⟨prev,_,_,_,walk,_⟩ := later
    exact walk.after prev
  have last := (Supplies.reachable init.1 path b.seat safe).meter
  have stable := first.eq init.1 "meter" (by decide +kernel)
  rw [b.face.after,start,last,gauge,gauge,(later.constant init.1 safe b.seat).1,←stable]
  have viewed := sheet_prior init.1 safe b (.inr first)
  obtain ⟨_,_,_,_,_,leg,key⟩ := second.leg init.1
  have enabled := List.all_eq_true.mp lifts _ leg.mem
  rw [key,bne_self_eq_false,Bool.false_or] at enabled
  obtain ⟨_,read,stored⟩ := leg.write enabled
  rw [Progress.view,Rule.Source.actual_view leg.mem] at read
  have rule : (Rule.Source.view (snapshot y)).now.lookup "x" =
      some (.many .seq ruleT (g.p.x.map (V.key "规则"))) :=
    (visible_lookup (by rfl) _).trans (configured dec init second.1 (k := "x") (by decide))
  have showRead : (Rule.Source.view (snapshot y)).now.lookup "meter" = y.now.lookup "meter" :=
    visible_lookup (by rfl) _
  rw [liftTerm,eval_cond (mc_eval rule viewed)] at read
  obtain ⟨val,look,typed⟩ := (Invariant.reachable_layout init.1 second.1).1.1 "meter" _ rfl
  change y.now.lookup "meter" = some val at look
  rw [stored]
  split at read
  · rename_i active
    rw [if_pos active]
    have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp active).1).2
    have mode := mc_module (g:=g) (z:=z) (sides_actual dec init) (List.contains_iff_mem.mp hit)
    obtain ⟨_,here⟩ := Gauge.on_path init.1 second.1
      ⟨z.m,by rw [mode];decide,configured dec init second.1 (k := "m") (by decide)⟩
    rw [here] at look
    cases look
    rcases typed_opt typed with impossible|⟨_,eq,ty⟩
    · contradiction
    cases eq
    obtain ⟨num,rfl⟩ := typed_nat ty
    rw [Incident.raised (showRead.trans here) (arg := .n 1) (k := 1) (by rw [E.n,eval.eq_1];rfl)] at read
    cases read
    rw [here]
  · rename_i neg
    rw [if_neg neg]
    rw [field_now (showRead.trans look)] at read
    cases read
    rw [look,Nat.add_zero]

end Joint.ModuleSupport.Delta.StartRound
