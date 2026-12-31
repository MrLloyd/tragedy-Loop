import Protagonist.ModuleRoundScholar
import Protagonist.ModuleEventNet

/-! 轮初提交的 G3 收支和公开盘面的精确对接。此处只需后续附身写入全在版图，
    不预设任何可选附身已发生。 -/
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
variable {size : Nat} {pick : Option String} {zones : List String} {p : Panel} {row : Row}


theorem clear_tokens (init : Flow.beginGame program extra j = .ok root)
    (reset : Passed root s u "复原") : u.now.lookup "tokens" = some (Ledger.cells []) := by
  have graph : program.nodes.all fun n => n.key != "复原" ||
      (Agree.containsWrite n.effect.pre "tokens" (expr "G5.清筹") &&
        !(n.effect.patch.map Prod.fst).contains "tokens") := by decide +kernel
  obtain ⟨_,_,_,_,_,leg,name⟩ := reset.leg init
  have processed := List.all_eq_true.mp graph _ leg.mem
  simp only [name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem] at processed
  obtain ⟨_,_,run,put⟩ := pre_lookup leg.run (Agree.containsWrite_mem processed.1)
    (by simpa using processed.2)
  have link : Linked program.library "G5.清筹" "_单位" (.empty .seq countT) := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call link,E.empty,eval.eq_1] at run
  cases run
  exact put

theorem carry : program.nodes.all fun n => n.key != "轮初提交" ||
    (n.effect.pre.isEmpty && Agree.containsWrite n.effect.patch "tokens" (expr "G3.收支")) := by
  decide +kernel

theorem applied (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) (first : Passed root u y "轮初强制")
    (second : Passed root y w "轮初提交") (later : Remainder root w x a)
    {c : String} (live : c ∈ e.start.post.living) :
    AllowedPanic g e c ((Received x a).count c "不安") := by
  have safe := intact_origin dec init
  obtain ⟨_,inputs⟩ := open_inputs dec init b
  have valid := inputs.valid _ (inputs.same.symm.subset live)
  have nonboard : c ∉ boardNames := (by decide +kernel : ∀ c ∈ characterNames, c ∉ boardNames) _ valid
  have postW := second.after
  obtain ⟨prev,n,_,_,act,key⟩ := second
  obtain ⟨_,mid,_,_,_,_,step⟩ := from_step init.1 prev act.norm act.lab act.sent
  have known := List.all_eq_true.mp carry _ step.node
  simp only [key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.isEmpty_iff] at known
  have full := (Invariant.reachable_layout init.1 prev).1
  obtain ⟨plus,added⟩ := Ledger.load full Ledger.tokenAccess.2.1
  obtain ⟨minus,removed⟩ := Ledger.load full Ledger.tokenAccess.2.2
  rw [Rule.Source.view,restrict,visible_lookup Ledger.tokenAccess.2.1] at added
  rw [Rule.Source.view,restrict,visible_lookup Ledger.tokenAccess.2.2] at removed
  have empty := (first.eq init.1 "tokens" (by decide +kernel)).trans (clear_tokens init.1 b.reset)
  have prior (k : String) : Rule.Source.prior n.node k = true := by rw [Rule.Source.prior,known.1];rfl
  have pool : Ledger.Reads (Rule.Source.view mid) ⟨[],minus,plus⟩ :=
    ⟨(visible_lookup Ledger.tokenAccess.1 _).trans ((step.frame (prior _)).trans empty),
     (visible_lookup Ledger.tokenAccess.2.2 _).trans ((step.frame (prior _)).trans removed),
     (visible_lookup Ledger.tokenAccess.2.1 _).trans ((step.frame (prior _)).trans added)⟩
  have paid := Track.character_net step act.ran (Agree.containsWrite_mem known.2) pool
    (Supplies.reachable init.1 postW b.seat safe) nonboard "不安"
  have path : Reach program root x := by
    obtain ⟨prev,_,_,_,walk,_⟩ := later
    exact walk.after prev
  obtain ⟨vals,stock,_⟩ := Ledger.reachable_stock init.1 postW
  rw [(Supplies.reachable init.1 path b.seat safe).count _ _ _ ((later.constant init.1 safe b.seat).2.trans stock),
    ← (Supplies.reachable init.1 postW b.seat safe).count _ _ _ stock,paid]
  simpa only [Ledger.net,show Ledger.measure (c,"不安") [] = 0 from rfl,Nat.zero_sub,Nat.zero_add] using allowance dec init b first added live

theorem initial_condition (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (data : PhaseSection root t a e s u x pre tail middle late)
    (b : Sheet root s u a e) (first : Passed root u y "轮初强制")
    (second : Passed root y w "轮初提交") (later : Remainder root w x a)
    (chosen : Chosen g e pick) (raw : Placed x.now size pick zones)
    (boards : ∀ z ∈ zones, z ∈ Make.boards) :
    Origins.InitialOK (exactScope z g d) e = true := by
  have actual := Supplies.reachable init.1 data.endAt b.seat (intact_origin dec init)
  have amount := meter_exact dec init b first second later
  have attachments := cards_checked raw actual boards (chosen_name dec init b chosen) chosen
  unfold Origins.InitialOK
  dsimp only
  rw [show (e.body.getLast?.map (·.post)).getD e.start.post = _ from data.last]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr amount,?_⟩,attachments⟩
  apply List.all_eq_true.mpr
  intro c mem
  rcases applied dec init b first second later mem with exactVal|⟨scholar,extra⟩
  · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr exactVal))
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr scholar,beq_iff_eq.mpr extra⟩))

end Joint.ModuleSupport.Delta.StartRound
