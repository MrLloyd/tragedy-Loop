import Protagonist.ModuleEventFoolOrigin
import Protagonist.ModuleIncidentMeter

/-! 316 只设置扣项。回到 317 的前盘，同一事件有人通过，愚者在通过者中，
    该项正好是此人的全部实不安。即使该人已死也要保留。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

open Delta Rule.Death Rule.Event.Evidence Rule.Space
variable {j : Lean.Json} {p p' : Panel} {e : Section} {row : Read} {v : Joint.View}
  {note key actor : String}

def foolControls (n : Node) :=
  (n.point != 316 || (boardKeys ++ ["eventActors"]).all (stableField n)) &&
  (n.point != 317 || n.key == "七愚者" && prior n "adds")

theorem fool_graph : Round.program.nodes.all foolControls = true := by decide +kernel

theorem pre_fool (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (pre : Reach Round.program root s)
    (act : ActualStep s t n l ms) (pt : n.node.point = 316)
    (pc : t.pc = pcAt "七愚者") :
    Board r g d t.now (Received t a) (Source.view (snapshot s)) ∧
    (Source.view (snapshot s)).now.lookup "eventActors" = t.now.lookup "eventActors" := by
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 pre
  have same (k : String) (mem : k ∈ boardKeys ++ ["eventActors"]) :
      (Source.view (snapshot s)).now.lookup k = t.now.lookup k := by
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fool_graph _ tr.mem)).1
    rw [pt,bne_self_eq_false,Bool.false_or] at ok
    rw [tr.unchanged (List.all_eq_true.mp ok k mem)]
    have all : (boardKeys ++ ["eventActors"]).all (fun k =>
      (grant Round.program.schema 310 .now k).isSome) := by decide +kernel
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ mem)
    exact window read
  exact ⟨board_at dec init (.extend pre act.edge) pc (by decide) (by decide) seat
    (fun k m => same k (List.mem_append_left _ m)),same _ (by decide)⟩

theorem charge_size {xs : List Ledger.Count} {m : Nat} (mem : ((k,"不安"),m) ∈ xs) :
    m ≤ Ledger.measure (k,"不安") xs := by
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem mem
  rw [Ledger.append]
  exact Nat.le_trans (by simp [Ledger.measure] : m ≤ Ledger.measure (k,"不安")
    (((k,"不安"),m)::tail)) (Nat.le_add_left _ _)

theorem charged_person {m : Nat} (board : Board r g d t.now p snap)
    (valid : a ∈ characterNames)
    (run : eval lib snap (("愚者",.key "卡" a)::env)
      (((fromCard (Casting.v "愚者")).pair (token "不安")).pair (Stock.count (Casting.v "愚者") "不安")) =
      .ok (Ledger.row ((k,"不安"),m))) :
    a = k ∧ p.count a "不安" = m := by
  have name : eval lib snap (("愚者",.key "卡" a)::env) (Casting.v "愚者") = .ok (.key "卡" a) := by
    rw [Casting.v,eval.eq_2];rfl
  have tok : eval lib snap (("愚者",.key "卡" a)::env) (token "不安") = .ok (.key "种类" "不安") := by
    rw [token,E.key,eval.eq_1];rfl
  have eq := eval_at_bin .pair (eval_at_bin .pair (Ledger.card_value (by decide) name valid) tok)
    (board.counter valid (by decide) name "不安")
  rw [E.pair,E.pair,eq] at run
  simpa [Binary.apply,Ledger.row,Ledger.code] using run


def AtCost (r : Seed) (g : Input) (d : Digits) (e : Section) (ev : Item)
    (p : Panel) (k : String) :=
  e.announced = true ∧ k ∈ ev.names ∧
    Origins.At (exactScope r g d) k (fun x => (exactScope r g d).current p k x == "愚者")

theorem fool_charge {xs : List Ledger.Count}
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (mc : r.m = "MC") (pc : t.pc = pcAt "七愚者") (seat : a ∈ who)
    (frame : Incident.From301 d root a e t)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (debit : OnDebit root t 317 snap env (Ledger.cells xs))
    (pos : 0 < Ledger.measure (k,"不安") xs) :
    AtCost r g d e ⟨key,actor⟩ (Received t a) k ∧
    (Received t a).count k "不安" ≤ Ledger.measure (k,"不安") xs := by
  obtain ⟨m,member⟩ := panic_positive pos
  obtain ⟨⟨s,pre,rfl,prior⟩,cost⟩ := debit
  rcases prior with ⟨_,bad⟩|⟨n,_,_,act,point⟩
  · contradiction
  obtain ⟨board,actors⟩ := pre_fool dec init seat pre act point pc
  obtain ⟨_,valid⟩ := Incident.listed dec line
  rw [mc] at valid
  have ordinary : (Item.mk key actor).crowd = false :=
    (by decide +kernel : ∀ x ∈ incidentRows, x.1 = "MC" → (Item.mk x.2.1 "").crowd = false) _ valid rfl
  obtain ⟨names,atSlot,sub,_,_,announced⟩ := frame.people init dec line ordinary
  obtain ⟨_,_,_,filter,eq,each⟩ := Event.Routes.each_collected (show eval _ _ _ Event.foolRemove = _ from cost)
  cases eq
  obtain ⟨item,held,_,made⟩ := each _ (List.mem_map_of_mem (f:=Ledger.row) member)
  obtain ⟨_,_,src,mem,test⟩ := Agree.kept (x:=item) filter ⟨_,_,_,rfl,held⟩
  rw [field_now (actors.trans atSlot)] at src
  cases src
  obtain ⟨_,_,_,eq,inside⟩ := mem
  cases eq
  have hit := announced.mpr (fun empty => by rw [empty] at inside;contradiction)
  obtain ⟨person,belongs,rfl⟩ := List.mem_map.mp (sub.subset inside)
  have known := (actor_names dec init line ordinary).2 _ belongs
  have name := listed dec init known
  obtain ⟨rfl,same⟩ := charged_person board name made
  obtain ⟨_,left,right⟩ := equal_values test
  rw [role,E.key,eval.eq_1] at right;cases right
  rw [board.current known name (by rw [Casting.v,eval.eq_2];rfl)] at left
  refine ⟨⟨hit,belongs,slot g d _,?_,beq_iff_eq.mpr (V.key.inj (Except.ok.inj left)).2⟩,?_⟩
  · rw [Origins.slot_one (Real.cast dec init) known];rfl
  · rw [same]; exact charge_size member


theorem fool_paid (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (mc : r.m = "MC") (seat : a ∈ who) (frame : Incident.From301 d root a e t)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms)
    (pt : n.node.point = 317) (paid : posts n.node = true)
    (nonboard : k ∉ boardNames)
    (loss : (Received u a).count k "不安" < (Received t a).count k "不安") :
    AtCost r g d e ⟨key,actor⟩ (Received t a) k ∧ (Received u a).count k "不安" = 0 := by
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 reach
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fool_graph _ leg.mem)).2
  simp only [pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
  have pc := leg.pc
  rw [ok.1] at pc
  have empty := Ledger.blank_before init.1 reach _ pc (by decide)
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨prior,slot,pool,snap,env,input,debit⟩ := from_debit init.1 reach act h (.inr pt) paid
  have adds := input.plus
  rw [Source.view,restrict,visible_lookup Ledger.tokenAccess.2.1,h.frame ok.2] at adds
  have none : pool.plus = [] := by
    have eq := Option.some.inj (adds.symm.trans empty)
    cases val : pool.plus with
    | nil => rfl
    | cons x xs => simp [val,Ledger.cells] at eq
  have pre := Supplies.reachable init.1 reach seat (intact_origin dec init)
  have afterP := Supplies.reachable init.1 (.extend reach act.edge) seat (intact_origin dec init)
  have net := stock_flow h act.ran slot prior input pre afterP k "不安" nonboard
  rw [pt] at debit
  rw [none,show Ledger.measure (k,"不安") [] = 0 from rfl,Nat.add_zero] at net
  have pos : 0 < Ledger.measure (k,"不安") pool.minus := by omega
  obtain ⟨selected,amount⟩ := fool_charge dec init mc pc seat frame line debit pos
  exact ⟨selected,by omega⟩

end Joint.ModuleSupport.Origin.Track
