import Protagonist.ModuleIncidentAttach
import Protagonist.ModuleEventBasis

/-! 原步同批的附着按原列追加。公开表若有变化，至少有一名真实受体的附着数严格增加。 -/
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

open Rule.Event Rule.Source Rule.Agree
variable {b : V} {gate : E} {dest : Exit} {vs : List V} {names : List String}

def appendedTo (names : List String) (x : V) :=
  ∃ ys, x = .many .seq placeT ys ∧
    ∀ y ∈ ys, ∃ name ∈ names, y = .key "位置" name ∧ name ≠ "库存"

theorem grouped_items {expr : E}
    (rows : eval lib snap env expr = .ok (.many .seq impactT vs))
    (allowed : ∀ b ∈ vs, AttachAt names b)
    (run : eval lib snap env (Event.projectAll expr 5 placeT) = .ok b) :
    appendedTo names b := by
  have empty : eval lib snap env (E.empty .seq placeT) = .ok (.many .seq placeT []) := by
    rw [E.empty,eval.eq_1];rfl
  rw [Event.projectAll,flat,Death.eval_at_fold rows empty] at run
  refine accumulates (appendedTo names) ⟨[],rfl,by simp⟩ run ?_
  intro prev x out hit prior step
  obtain ⟨ys,rfl,already⟩ := prior
  obtain ⟨zs,project,ok⟩ := allowed x hit
  let args := ("并项",x)::("累计." ++ "并项",V.many .seq placeT ys)::env
  have read : eval lib snap args (Casting.v "并项") = .ok x := by rw [Casting.v,eval.eq_2];rfl
  have older : eval lib snap args (acc "并项") = .ok (.many .seq placeT ys) := by
    rw [acc,Casting.v,eval.eq_2];rfl
  rw [E.cat,Death.eval_at_bin _ older (project read)] at step
  cases step
  refine ⟨ys ++ zs,rfl,?_⟩
  intro y m
  exact (List.mem_append.mp m).elim (already _) (ok _)

theorem attached_changed (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root s) (act : ActualStep s u n l ms)
    (pt : n.node.point = 311)
    (frozen : s.now.lookup "eventBatch" = some (.many .seq impactT vs))
    (allowed : ∀ b ∈ vs, AttachAt names b) :
    (∀ a, hosts u.now a = hosts s.now a) ∨
      ∃ name ∈ names, hosts s.now name < hosts u.now name := by
  obtain ⟨env,mid,_,_,_,_,h⟩ := from_step init reach act.norm act.lab act.sent
  have ok := List.all_eq_true.mp Track.guarded _ h.node
  simp only [Track.guards,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at ok
  have rows : eval program.library (Source.view mid) env Event.batch =
      .ok (.many .seq impactT vs) := by
    apply field_now
    exact (visible_lookup (by rfl) _).trans ((h.frame (KeyImpact.body_of h pt).2.1).trans frozen)
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init reach).1.1 "attached" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  change s.now.lookup "attached" = _ at read
  have earlier : (Source.view mid).now.lookup "attached" = some (.many .seq placeT xs) :=
    (visible_lookup (by rfl) _).trans ((h.frame ok.1.1.2).trans read)
  obtain ⟨_,run,lookup⟩ := Delta.patch_at h act.ran (containsWrite_mem ok.2)
  rw [Track.attachment,E.cat,eval.eq_5,field_now earlier] at run
  obtain ⟨_,done,more⟩ := ok_bind run
  cases done
  obtain ⟨_,part,result⟩ := ok_bind more
  obtain ⟨ys,rfl,each⟩ := grouped_items rows allowed part
  cases result
  change u.now.lookup "attached" = some (.many .seq placeT (xs ++ ys)) at lookup
  cases ys with
  | nil =>
    left
    intro name
    rw [hosts,hosts,Invariant.items,Invariant.items,lookup,read,List.append_nil]
  | cons y ys =>
    obtain ⟨name,hit,rfl,valid⟩ := each y List.mem_cons_self
    refine .inr ⟨_,hit,?_⟩
    rw [hosts,hosts,if_neg valid,if_neg valid,Invariant.items,Invariant.items,lookup,read]
    simp [List.count_append,List.count_cons]

def BodyTargets (d : Digits) (e : Section) (names : List String) :=
  Attaches d e names ∨
  (names = [] ∧ ∃ key, Keyed d e key ∧ (simpleEffect key).attachments = .empty .seq placeT)

theorem body_attachment (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (yes : e.announced = true) (allowed : BodyTargets d e names) (hit : r ∈ e.body)
    (changed : r.post.attached ≠ r.prior.attached) :
    ∃ name ∈ names, (r.prior.attached.lookup name).getD 0 < (r.post.attached.lookup name).getD 0 := by
  have kind : r.kind = "盘面" := by
    apply Classical.byContradiction
    intro h
    exact changed (congrArg Panel.attached ((Track.read_shape init dec reach mem hit).2 h))
  obtain ⟨s,u,n,l,ms,pre,act,pos,_,seat,f⟩ := rewind init dec reach mem hit
  have safe := intact_origin dec init
  have seen := seen_panel init.1 pre act.norm act.lab act.ran act.sent seat safe pos kind
  have visible := (exact_series init.1 pre act pos kind seen).2
  by_cases commit : n.node.point = 311
  · obtain ⟨_,_,_,_,_,_,before,frame⟩ := f.before311 init dec act commit
    have targets : ∃ vs, s.now.lookup "eventBatch" = some (.many .seq impactT vs) ∧
        ∀ b ∈ vs, AttachAt names b := by
      rcases allowed with ok|⟨rfl,k,held,no⟩
      · exact same_targets before init dec frame yes ok
      exact zero_targets before init dec frame held no
    obtain ⟨_,saved,each⟩ := targets
    obtain ⟨name,valid,lt⟩ := (attached_changed init.1 pre act commit saved each).resolve_left
      (fun eq => changed (visible eq))
    refine ⟨_,valid,?_⟩
    rw [seen.before,seen.after,(Supplies.reachable init.1 pre seat safe).attached,
      (Supplies.reachable init.1 (.extend pre act.edge) seat safe).attached]
    exact lt
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 pre
  have good := List.all_eq_true.mp still_graph _ tr.mem
  have point := f.point init.1 safe act
  simp only [stillKeys,List.contains_iff_mem.mpr point,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_eq_false_iff_ne.mpr commit] at good
  exact False.elim (changed (visible (fun x => by
    rw [hosts,hosts,Invariant.items,Invariant.items,tr.unchanged good.1.1.1.2])))

end Joint.ModuleSupport.Origin.Incident
