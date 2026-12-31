import Protagonist.ModuleIncidentStatic
import Protagonist.ModuleUseStock

/-! 310 未产生角色死亡请求时，311 不扣护。空增减列只会改变稀疏实物表的排列。 -/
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

open Rule.Source Rule.Agree Rule.Ledger
variable {vs : List V} {b : V} {gate : E} {dest : Exit}
  {sel : Normal} {lbl : Label} {en : Row}

theorem empty_expense (run : eval program.library snap env (Casting.expr "G3.冻结死亡") = .ok b)
    (no : Track.Unhurt b) :
    eval program.library snap env Event.spent = .ok (Ledger.cells (Track.charges [])) := by
  obtain ⟨hero,rfl⟩ := no
  rw [Event.spent,collect,flat,eval.eq_8,eval.eq_4,E.first,eval.eq_4,E.second,eval.eq_4,run,
    E.empty,eval.eq_1]
  rfl

theorem static_update (init : Flow.beginGame program extra j = .ok root)
    (pre : Reach program root t) (act : ActualStep t u n l ms)
    (h : FromStep t n l ms env mid raw old post wire) (pt : n.node.point = 311)
    (state : StaticState t.now) (run : eval program.library (Source.view (snapshot t)) env
      (Casting.expr "G3.冻结死亡") = .ok b) (no : Track.Unhurt b) :
    EqualStock t u := by
  have checked := List.all_eq_true.mp Track.cost_nodes _ h.node
  simp only [Track.costNode,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at checked
  obtain ⟨xs,minus,plus,pool,o,a,m⟩ :=
    Track.charges_read h (Invariant.reachable_layout init pre).1 pt (empty_expense run no)
  have hit := fun {xs : List Ledger.Count} (eq : some (Ledger.cells xs) =
      some (.many .seq countT [])) => (Ledger.injective (xs:=xs) (ys:=[])).mp (Option.some.inj eq)
  cases hit (a.symm.trans state.adds)
  cases hit (m.symm.trans state.removes)
  obtain ⟨_,lookup,good⟩ := Ledger.reachable_stock init pre
  cases Ledger.injective.mp (Option.some.inj (lookup.symm.trans o))
  obtain ⟨_,result,written⟩ := Delta.patch_at h act.ran (containsWrite_mem checked.2)
  rw [Rule.Progress.unit_call (body:=Stock.balances) ⟨_,_,rfl,rfl,rfl⟩] at result
  obtain ⟨ys,rfl,perm⟩ := Notice.Use.empty_balance (Ledger.reachable_roster init pre) good pool result
  exact ⟨_,_,o,written,perm⟩

theorem StaticState.after (state : StaticState t.now)
    (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root t) (act : ActualStep t u n l ms) (pt : n.node.point = 311) :
    EqualStock t u ∧ Invariant.items u.now "dead" ⊆ Invariant.items t.now "dead" := by
  obtain ⟨_,mid,_,_,_,_,h⟩ := from_step init reach act.norm act.lab act.sent
  obtain ⟨⟨⟨prev,prep⟩,update⟩,_⟩ := Track.submit_cases h.node pt
  obtain ⟨_,run,saved⟩ := h.pre_read prep
  obtain ⟨bag,get,outside⟩ := state.noTargets
  have requests : (Source.view (snapshot t)).now.lookup "deathRequests" = some bag :=
    (visible_lookup (t:=Death.bagTy) (by decide +kernel) _).trans get
  have frozen := Track.unhurt_given outside requests run
  refine ⟨static_update init reach act h pt state run frozen,?_⟩
  have field : (Source.view mid).now.lookup "frozenDeath" = _ :=
    (visible_lookup (t:=Death.changesTy) (by decide +kernel) _).trans saved
  obtain ⟨_,apply,write⟩ := Delta.patch_at h act.ran (containsWrite_mem update)
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init (.extend reach act.edge)).1.1 "dead" _ rfl
  change u.now.lookup "dead" = _ at read
  rw [write] at read;cases read
  obtain ⟨_,rfl,_⟩ := typed_many ty
  intro x pos
  rw [Invariant.items,write] at pos
  have old := Track.no_fresh field frozen apply (x:=x) ⟨_,_,_,rfl,pos⟩
  rw [Invariant.items,Track.board_visible _ "dead" (by decide),
    h.frame (List.all_eq_true.mp prev "dead" (by decide))] at old
  exact old

theorem no_paid (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (k : Keyed d e key) (hit : InBatch e r) : False := by
  obtain ⟨s,u,n,l,ms,prev,act,pre,afterP,pt,f⟩ := Track.paid311 init dec reach mem hit
  obtain ⟨_,_,_,_,_,_,_,_,_,seat,_⟩ := rewind init dec reach mem hit.1
  obtain ⟨_,_,_,_,_,_,before,frame⟩ := f.before311 init dec act pt
  obtain ⟨⟨xs,ys,get,read,perm⟩,dead⟩ := (simple_state before init dec frame k).after init.1 prev act pt
  have safe := intact_origin dec init
  have x := hit.2
  simp only [Read.spent,Read.hasDeath,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at x
  rcases x with ⟨k,pos,loss⟩|⟨⟨⟨k,kind⟩,amount⟩,pos,rfl,cost⟩
  · rw [afterP,(Sites.reachable init.1 (.extend prev act.edge) seat safe).dead] at pos
    have old := (Sites.reachable init.1 prev seat safe).dead k |>.mpr (dead pos)
    simp [pre,old] at loss
  have amountEq : r.prior.count k "护" = amount := by
    rw [Panel.count,(((Track.read_shape init dec reach mem hit.1).1.1.lookup _ _).mp pos).2]
  change r.post.count k "护" < amount at cost
  rw [← amountEq,pre,afterP,(Supplies.reachable init.1 prev seat safe).count _ _ _ get,
    (Supplies.reachable init.1 (.extend prev act.edge) seat safe).count _ _ _ read,
    equal_measure perm] at cost
  exact Nat.lt_irrefl _ cost

end Joint.ModuleSupport.Origin.Incident
