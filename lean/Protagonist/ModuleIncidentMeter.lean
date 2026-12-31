import Protagonist.ModuleIncidentFields

/-! MC 在真实 301 发生入口的槽增量。黑猫优先于猎奇杀人或银色子弹，所有数值取同一原盘。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}


theorem listed (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    ∃ title, (z.m,key,title) ∈ incidentRows := by
  obtain ⟨⟨m,id,title⟩,yes,eq⟩ := List.mem_map.mp (event_title (actor:=actor) (actor_domain dec line).1)
  have mode : m = z.m := beq_iff_eq.mp (List.mem_filter.mp yes).2
  have k : id = key := (V.key.inj (Prod.mk.inj eq).1).2
  exact ⟨title,mode ▸ k ▸ (List.mem_filter.mp yes).1⟩

theorem mc_card (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (mc : z.m = "MC") : actor ∈ characterNames := by
  obtain ⟨_,valid⟩ := listed dec line
  rw [mc] at valid
  have ok : ∀ x ∈ incidentRows, x.1 = "MC" → (Item.mk x.2.1 "").crowd = false := by decide +kernel
  exact (actor_names dec init line (ok _ valid rfl)).1

def gain (actor key : String) : Nat :=
  if actor == "黑猫" then 1 else if key == "MC.E8" then 2 else if key == "MC.E11" then 0 else 1

theorem amount (h : EventAt snap ⟨key,actor⟩) (card : actor ∈ characterNames)
    (lib : Library) (env : Row) :
    eval lib snap env Event.introGain = .ok (.n (gain actor key)) := by
  have own := h.card card lib env
  have cat : eval lib snap env Event.cat = .ok (.b (actor == "黑猫")) :=
    cmp own (by rw [Casting.card,E.key,eval.eq_1];rfl)
  have actual := h.actual lib env
  have test (s) : eval lib snap env (Event.actual.eq (Casting.event s)) = .ok (.b (key == s)) :=
    cmp actual (by rw [Casting.event,E.key,eval.eq_1];rfl)
  rw [Event.introGain,Death.eval_cond cat,gain]
  split
  · rw [E.n,eval.eq_1];rfl
  rw [Death.eval_cond (test _)]
  split
  · rw [E.n,eval.eq_1];rfl
  rw [Death.eval_cond (test _)]
  split <;> rw [E.n,eval.eq_1] <;> rfl

theorem raised {n k : Nat} {arg : E}
    (prior : snap.now.lookup "meter" = some (.just (.n n)))
    (input : eval program.library snap env arg = .ok (.n k)) :
    eval program.library snap env (Dusk.up arg) = .ok (.just (.n (n+k))) := by
  have yes : eval program.library snap env (present (f "meter")) = .ok (.b true) := by
    rw [present,eval.eq_4,field_now prior];rfl
  have pair : eval program.library snap env (Stock.meter.pair arg) = .ok (.pair (.n n) (.n k)) := by
    rw [E.pair,eval.eq_5,Stock.meter,Casting.get,eval.eq_5,field_now prior,E.n,eval.eq_1,input];rfl
  have source : locate Dusk.rise.key program.library =
      some (Dusk.rise,Progress.after program.library Dusk.rise.key) := rfl
  rw [Dusk.up,Stock.mapMeter,Death.eval_cond yes,if_pos rfl,eval.eq_4,Death.eval_at_call pair source]
  simp only [Dusk.rise,E.first,E.second,eval.eq_5,eval.eq_4,v,eval.eq_2]
  rfl

def startMeter := E.cond Event.gainAtEntry (Dusk.up Event.introGain) (f "meter")

theorem mc_meter (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (mc : z.m = "MC") (yes : e.announced = true) :
    (Received u a).meter = e.start.prior.meter + gain actor key := by
  have board := h.at_board dec init
  have mode : s.now.lookup "m" = some (.key "模组" z.m) := configured dec init h.pre (by decide)
  obtain ⟨value,here⟩ := Gauge.on_path init.1 h.pre ⟨_,by rw [mc];decide,mode⟩
  obtain ⟨_,look,typed⟩ := board.full "meter" _ rfl
  rw [here] at look
  cases look
  rcases typed_opt typed with impossible|⟨_,eq,ty⟩
  · contradiction
  cases eq
  obtain ⟨num,rfl⟩ := typed_nat ty
  have start : (Source.view mid).now.lookup "meter" = some (.just (.n num)) := by
    have graph : program.nodes.all (fun n => n.point != 301 || Source.prior n "meter") := by decide +kernel
    have safe := List.all_eq_true.mp graph _ h.step.node
    rw [h.point,bne_self_eq_false,Bool.false_or] at safe
    rw [Source.view,restrict,visible_lookup (t:=.opt .nat) (by rfl),h.step.frame safe,here]
  have config : (Source.view mid).now.lookup "m" = some (.key "模组" "MC") := by
    obtain ⟨_,_,inst⟩ := h.step.before
    have same := (install_frame inst).2.2 "m" (.inr (Invariant.no_config_write _ _ _ (by decide) _))
    rw [Source.view,restrict,visible_lookup (t:=scopeT) (by rfl),same]
    rw [mc] at mode
    exact mode
  have active : eval program.library (Source.view mid) env Event.gainAtEntry = .ok (.b true) := by
    have pass := h.actual
    rw [yes] at pass
    apply both_yes.mpr
    exact ⟨pass,by rw [moduleIs,E.eq,eval.eq_5,field_now config,E.key,eval.eq_1]
                   simp [Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
  obtain ⟨_,run,put⟩ := patch_at h.step h.edge (k:="meter") (x:=startMeter)
    (Agree.containsWrite_mem (by rw [on_occurrence h];decide +kernel))
  rw [startMeter,Death.eval_cond active,if_pos rfl,raised start
    (amount (h.item line).2 (mc_card dec init line mc) _ _)] at run
  cases run
  have after := Supplies.reachable init.1 (.extend h.pre (edge_iff.mpr ⟨_,h.norm,h.legal,h.edge⟩)) h.seat (intact_origin dec init)
  rw [after.meter,board.sync.meter,gauge,gauge,put,here]

end Joint.ModuleSupport.Origin.Incident
