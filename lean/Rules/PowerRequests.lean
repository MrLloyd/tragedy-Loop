import Rules.PowerRequestsForce
import Rules.PowerRequestsAction

/-! 五强制、五任意与九任意的实际提交请求。通过程序入边追溯同一步的准备表与正式写。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def powerBills := ["五提交","任意提交"]

namespace Power
def directAdd := (E.call "G12.声明" Flow.x).second.first
def directTake := (E.call "G12.声明" Flow.x).second.second.first
def forcedTake := debitExpr (f "jointChoice")
def forcedAdd := forcedCredits (f "jointChoice") forcedTake
def edges (n : Node) (g : E) : Target → Bool
  | .jump "五提交" =>
      (Agree.containsWrite n.effect.pre "jointChoice" (Agree.forcedChoice false) ||
       Agree.containsWrite n.effect.pre "jointChoice" (Agree.forcedChoice true)) &&
      Agree.containsWrite n.effect.patch "adds" forcedAdd &&
      Agree.containsWrite n.effect.patch "removes" forcedTake &&
      Event.Evidence.frame n "tokens" && Source.prior n "tokens"
  | .jump "任意提交" =>
      sameE g isAct &&
      Agree.containsWrite n.effect.patch "adds" (.cond isAct directAdd (f "adds")) &&
      Agree.containsWrite n.effect.patch "removes" (.cond isAct directTake (f "removes")) &&
      Event.Evidence.frame n "tokens" && Source.prior n "tokens" &&
      Source.prior n "roster" && Source.prior n "loc" && Source.prior n "dead"
  | _ => true

theorem traced : program.nodes.all (fun n =>
    n.effect.exits.all (fun e => edges n e.1 (target e.2))) = true := by decide +kernel

theorem actual {t b} (r : Reads (Source.view (snapshot t)) b) :
    Reads (snapshot t) b := by
  obtain ⟨a,d,c⟩ := r
  simp only [Source.view,restrict,visible_lookup tokenAccess.1,
    visible_lookup tokenAccess.2.1,visible_lookup tokenAccess.2.2] at a d c
  exact ⟨a,d,c⟩

theorem direct {s env b} (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells b.old))
    (add : eval program.library s env directAdd = .ok (cells b.plus))
    (take : eval program.library s env directTake = .ok (cells b.minus)) :
    Requests (Invariant.entityPlaces s.now) b := by
  rw [directAdd,E.first,eval.eq_4] at add
  obtain ⟨payload,row,p⟩ := ok_bind add
  rw [directTake,E.first,eval.eq_4] at take
  obtain ⟨tail,second,m⟩ := ok_bind take
  rw [E.second,eval.eq_4,row] at second
  rw [E.second,eval.eq_4] at row
  obtain ⟨out,call,e⟩ := ok_bind row
  cases out <;> try contradiction
  cases e
  cases payload <;> try contradiction
  cases p
  cases second
  cases tail <;> try contradiction
  cases m
  rcases declared ready look call _ _ rfl _ _ _ rfl with plain|⟨_,_,_,ok,k,h,a,d⟩
  · exact certified_requests plain
  · exact Friend.moved ok k h a d

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}
  {b : Pool}

theorem elective (full : Complete program.schema (snapshot s)) (scope : Scope s.now)
    (e : Transit s t l n env g out) (path : edges n.node g (.jump "任意提交") = true)
    (r : Reads (snapshot t) b) : Requests (Invariant.entityPlaces t.now) b := by
  change (sameE g isAct &&
      Agree.containsWrite n.node.effect.patch "adds" (.cond isAct directAdd (f "adds")) &&
      Agree.containsWrite n.node.effect.patch "removes" (.cond isAct directTake (f "removes")) &&
      Event.Evidence.frame n.node "tokens" && Source.prior n.node "tokens" &&
      Source.prior n.node "roster" && Source.prior n.node "loc" && Source.prior n.node "dead") = true at path
  simp only [Bool.and_eq_true] at path
  obtain ⟨⟨⟨⟨⟨⟨⟨test,plus⟩,minus⟩,stock⟩,prior⟩,roster⟩,loc⟩,dead⟩ := path
  obtain ⟨mid,ids,prep,d⟩ := Source.layer full e.mem e.run e.bound (Agree.containsWrite_mem plus)
  have active := e.guard
  rw [sameE_eq test,Agree.act_fixed _ _ (Source.view mid)] at active
  obtain ⟨_,add,a⟩ := d.after _ _ (Agree.containsWrite_mem plus)
  obtain ⟨_,take,m⟩ := d.after _ _ (Agree.containsWrite_mem minus)
  rw [Death.eval_cond active,if_pos rfl] at add take
  rw [show t.now.lookup "adds" = _ from r.plus] at a
  rw [show t.now.lookup "removes" = _ from r.minus] at m
  cases a
  cases m
  have ready : Scope mid.now := scope.same (d.priorField _ roster)
    (d.priorField _ loc) (d.priorField _ dead)
  have look : (Source.view mid).now.lookup "tokens" = some (cells b.old) :=
    (visible_lookup tokenAccess.1 _).trans ((d.priorField _ prior).trans
      ((Event.Evidence.same_field e.run stock).symm.trans r.old))
  have same := Invariant.write_locked (p:=program)
    (Invariant.no_config_write _ _ "roster" (by decide)) e.raw
  rw [Friend.places_same (r:=t.now) (t:=(Source.view mid).now)
    (same.trans ((d.priorField _ roster).symm.trans (visible_lookup shared_fields.1 _).symm))]
  exact direct ready.current look add take

theorem forced (full : Complete program.schema (snapshot s)) (scope : Scope s.now)
    (e : Transit s t l n env g out) (path : edges n.node g (.jump "五提交") = true)
    (stock : Ready t.now) (r : Reads (snapshot t) b) : Requests (Invariant.entityPlaces t.now) b := by
  change ((Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice false) ||
       Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice true)) &&
      Agree.containsWrite n.node.effect.patch "adds" forcedAdd &&
      Agree.containsWrite n.node.effect.patch "removes" forcedTake &&
      Event.Evidence.frame n.node "tokens" && Source.prior n.node "tokens") = true at path
  simp only [Bool.and_eq_true,Bool.or_eq_true] at path
  obtain ⟨⟨⟨⟨choice,plus⟩,minus⟩,unchanged⟩,prior⟩ := path
  have preItem : ∃ asking, ("jointChoice",Agree.forcedChoice asking) ∈ n.node.effect.pre := by
    rcases choice with h|h
    · exact ⟨false,Agree.containsWrite_mem h⟩
    · exact ⟨true,Agree.containsWrite_mem h⟩
  obtain ⟨ask,mem⟩ := preItem
  obtain ⟨mid,ids,prep,d⟩ := Source.layer full e.mem e.run e.bound (Agree.containsWrite_mem plus)
  obtain ⟨_,add,a⟩ := d.after _ _ (Agree.containsWrite_mem plus)
  obtain ⟨_,take,m⟩ := d.after _ _ (Agree.containsWrite_mem minus)
  rw [show t.now.lookup "adds" = _ from r.plus] at a
  rw [show t.now.lookup "removes" = _ from r.minus] at m
  cases a
  cases m
  obtain ⟨x,run,member⟩ := written_eval d.first mem
  rw [Source.actual_view e.mem] at run
  have here := install_present d.installed member
  have access : grant program.schema 310 .now "jointChoice" = some (Joint.row jointT) := by decide +kernel
  have valid : Typed x (Joint.row jointT) := by
    obtain ⟨field,found,eq⟩ := permission access
    obtain ⟨_,look,typed⟩ := (install_complete full d.installed).1 _ _ found
    rw [here] at look
    cases look
    rw [eq]
    exact typed
  obtain ⟨us,rfl⟩ := decode_slips valid
  have data : (Source.view mid).now.lookup "jointChoice" = some (packedSlips us) :=
    (visible_lookup access _).trans here
  have base : s.now.lookup "tokens" = some (cells b.old) :=
    (Event.Evidence.same_field e.run unchanged).symm.trans r.old
  have look : (Source.view mid).now.lookup "tokens" = some (cells b.old) :=
    (visible_lookup tokenAccess.1 _).trans ((d.priorField _ prior).trans base)
  rw [forcedAdd,forcedTake,credit_exact look data] at add
  rw [forcedTake,debit_exact (field_now data)] at take
  have same := Invariant.write_locked (p:=program)
    (Invariant.no_config_write _ _ "roster" (by decide)) e.raw
  rw [Friend.places_same (r:=t.now) (t:=(Source.view (snapshot s)).now)
    (same.trans (visible_lookup shared_fields.1 _).symm)]
  have choice := joint scope.current ((visible_lookup tokenAccess.1 _).trans base) run
  have eq : b = ⟨b.old,debits us,credits b.old us⟩ := by
    rw [injective.mp (Except.ok.inj add),injective.mp (Except.ok.inj take)]
  have guard := (stock.with_old r.old).guard
  rw [eq]
  exact forced_requests guard choice

end Power

theorem power_ready {c first s b} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (stock : Ready s.now)
    (scope : ∀ t, Reach program first t → Scope t.now)
    (pc : ∃ k ∈ powerBills, s.pc = pcAt k)
    (r : Reads (Source.view (snapshot s)) b) : Requests (Invariant.entityPlaces s.now) b := by
  obtain ⟨k,keys,here⟩ := pc
  cases reach with
  | initial =>
    rw [(Finale.initial_control init).2] at here
    rw [← same_pc here] at keys
    exact False.elim ((by decide : "首队长" ∉ powerBills) keys)
  | extend prev edge =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev edge
    have path := List.all_eq_true.mp (List.all_eq_true.mp Power.traced n.node e.mem) (g,out) e.entry
    change Power.edges n.node g (target out) = true at path
    rw [e.jump here] at path
    have full := (Invariant.reachable_layout init prev).1
    simp only [powerBills,List.mem_cons,List.not_mem_nil,or_false] at keys
    rcases keys with rfl|rfl
    · exact Power.forced full (scope _ prev) e path stock (Power.actual r)
    · exact Power.elective full (scope _ prev) e path (Power.actual r)

end Rule.Ledger
