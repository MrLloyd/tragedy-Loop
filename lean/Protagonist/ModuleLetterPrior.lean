import Protagonist.ModuleLetterFinal

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}
variable {ms old : List Message} {mid post : Snapshot} {raw wire : V} {m : Message}

theorem final_first {raw old m} (lib : Library) (snap : Snapshot) (env : Row)
    (read : messages raw = .ok old) (inside : m ∈ old)
    (label : m.kind = "终局") (lookup : env.lookup "原消息" = some raw) :
    eval lib snap env (anyOf "消息" (v "原消息") orderTest) = .ok (.b true) := by
  obtain ⟨a,b,⟨k,t,xs,rfl,mem⟩,_⟩ := message_value read inside
  cases k <;> try contradiction
  have rawEval : eval lib snap env (v "原消息") = .ok (.many .seq t xs) := by
    rw [v,eval.eq_2,lookup];rfl
  rw [any_of (by decide) rawEval lastTag (last_tag read)]
  have last : xs.any lastTag = true := List.any_eq_true.mpr ⟨_,mem,by rw [lastTag,label]; rfl⟩
  rw [last]

theorem end_layout {s raw old wire ms m} (inside : m ∈ old) (label : m.kind = "终局")
    (rawOk : messages raw = .ok old)
    (pub : eval Round.program.library s [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok ms) :
    ∃ d ds prefix' tail, eval deltaLib s Origin.unitEnv History.delta = .ok d ∧ messages d = .ok ds ∧
      Quiet prefix' ∧
      ms = prefix' ++ (old ++ ds) ++ tail := by
  change eval _ _ _ History.publish = _ at pub
  rw [History.publish,eval.eq_7] at pub
  obtain ⟨delta,x,p⟩ := ok_bind pub
  have h := delta_eval x
  rw [eval.eq_7] at p
  obtain ⟨sent,y,read⟩ := ok_bind p
  obtain ⟨_,_,part,tail,left,secret,decLeft,decSec,rfl⟩ := cat_decode read dec
  obtain ⟨_,_,pre,body,flag,field,decFlag,decBody,rfl⟩ := cat_decode left decLeft
  have quiet1 := quiet_decode (flag_silent flag) decFlag
  rw [v,eval.eq_2] at field
  cases field
  have condition := final_first Round.program.library s
    [("差分",delta),("原消息",raw)] rawOk inside label rfl
  unfold orderTest at condition
  rw [Death.eval_cond condition,if_pos rfl] at y
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  obtain ⟨t',ys,rfl⟩ := delta_seq h
  have branch := y
  all_goals
    simp only [E.cat,eval.eq_5,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at branch
    cases branch
    obtain ⟨_,_,_,eq,z⟩ := decBody
    cases eq
    rw [Machine.messages,arrange,List.mapM_append] at z
    obtain ⟨a,first,z⟩ := ok_bind z
    obtain ⟨b,last,z⟩ := ok_bind z
    cases z
  · cases Except.ok.inj (rawOk.symm.trans first)
    exact ⟨_,b,pre,tail,h,last,quiet1,rfl⟩

theorem terminal_prior (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t)
    (h : FromStep t n l ms env mid raw old post wire)
    (mem : r ∈ slice t a ms) (kind : r.kind = "终局")
    (inside : m ∈ old) (name : m.kind = "终局") : r.prior = Received t a := by
  obtain ⟨_,ds,head,tail,_,_,pre,e⟩ := end_layout inside name h.decoded h.publish h.published
  have quiet : Quiet (head ++ old) := pre.append (h.no_panels init reach)
  have layout : col a ms = col a head ++ col a old ++ col a (ds ++ tail) := by
    simp only [e,col_append,List.append_assoc]
  have all := (Action.published h.decoded h.publish h.published a).1
  change (col a ms).filter Action.relevant = (col a old).filter Action.relevant at all
  rw [layout,List.filter_append,List.filter_append] at all
  have none : (col a (ds ++ tail)).filter Action.relevant = [] := by
    have z := congrArg List.length all
    simp only [List.length_append] at z
    exact List.length_eq_zero_iff.mp (by omega)
  change r ∈ records (Received t a) _ (col a ms) at mem
  rw [layout,← col_append,records_append] at mem
  rcases List.mem_append.mp mem with hit|hit
  · exact quiet_prior (quiet.col a) hit
  obtain ⟨_,_,_,eq,rfl⟩ := (records_iff _ _ _ _).mp hit
  change Prod.fst _ = _ at kind
  rw [eq,List.filter_append,List.filter_cons,if_pos
    (show Action.relevant _ = true by rw [Action.relevant,kind];rfl)] at none
  simp at none

def finalNode (n : Node) :=
  !Tagged.allowed n.point "终局" || plainKeys.contains n.key ||
    (n.key == "分流" && n.effect.pre.isEmpty && sameE n.effect.messages (Finale.finishMsg Round.winNow)) ||
    (!beforeReset.contains n.key && !earlyKeys.contains n.key && !Plot.awaySites.contains n.key &&
      Phase.ready n && sameE n.effect.messages (Finale.finishMsg Phase.win))

def forkNode (n : Node) :=
  !endingKeys.contains n.key || stableField n "phase" ||
    (n.key == "分流" && n.point == 83 && singleWrite n "phase" Round.phaseAfter)

theorem final_nodes : Round.program.nodes.all (fun n => finalNode n && forkNode n) = true := by
  decide +kernel

theorem mid_seen (h : FromStep t n l ms env mid raw old post wire) {k}
    (known : Rule.Source.prior n.node k = true) :
    (restrict Round.program.schema n.node.point mid).now.lookup k =
    (Rule.Progress.view n.node.point t).now.lookup k :=
  Phase.lifted (h.frame known)

theorem tail_seen (h : FromStep t n l ms env mid raw old post wire)
    (ready : Phase.ready n.node = true) :
    Holds (restrict Round.program.schema n.node.point mid) (Rule.Progress.view n.node.point t) := by
  intro k ne
  apply mid_seen h
  have fixed : k ∉ n.node.effect.pre.map Prod.fst := by
    intro z
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp z
    exact ne (beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).1 w mem))
  simpa [Rule.Source.prior] using fixed

theorem at_split (h : FromStep t n l ms env mid raw old post wire)
    (blank : n.node.effect.pre.isEmpty = true) :
    mid = snapshot t := by
  obtain ⟨_,rows,inst⟩ := h.before
  rw [List.isEmpty_iff.mp blank] at rows
  have e : _ := writes_names rows
  rw [List.map_nil] at e
  cases List.map_eq_nil_iff.mp e
  cases inst;rfl

end Joint.ModuleSupport.Letters
