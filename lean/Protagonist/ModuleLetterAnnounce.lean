import Protagonist.ModuleLetterPrior
import Protagonist.ModuleEndKeys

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
variable {ms old : List Message} {mid post : Snapshot} {raw wire : V} {m : Message} {v : Joint.View}
variable {z : State} {row : Row}

theorem rootMode (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") : ModuleLL root.now := by
  have val := configured dec init .initial (k:="m") (by decide)
  change root.now.lookup "m" = some (.key "模组" s.m) at val
  rw [ll] at val;exact val

theorem tail_win (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") (seat : v.seat ∈ who) (reach : Reach Round.program root t)
    (tr : Transit t u l n row guard out) (rest : Reach Round.program t z)
    (h : FromStep t n l ms env mid raw old post wire)
    (inside : m ∈ old) (ev : canon ("终局",m.args) = r.msg) (prior : r.prior = Received t v.seat)
    (later : n.node.key ∉ beforeReset) (late : n.node.key ∉ earlyKeys)
    (settled : n.node.key ∉ Plot.awaySites) (ready : Phase.ready n.node = true)
    (form : sameE n.node.effect.messages (Finale.finishMsg Phase.win) = true) :
    Origins.LettersOK (observed z q v) (exactScope s g d) r := by
  have run := h.read
  rw [sameE_eq form] at run
  obtain ⟨wins,read,busy,line⟩ := announced run h.decoded inside
  rw [Phase.win,frame_read env (tail_seen h ready)] at read
  have clock := panel_phase init.1 reach seat (intact_origin dec init)
  have known := (phase_at tr.mem).trans clock
  have mode := rootMode dec init ll
  obtain ⟨xs,auth,saved,_⟩ := during init.1 mode reach tr.pc late rest q v
  have ord := (List.mem_filter.mp auth).1
  have locked : LockedAt g xs (off s g d r.prior) t.now r.prior.phase wins := by
    rw [prior]
    rcases pending_lock dec init mode seat reach tr.pc ord saved clock with blank|⟨prior,look,ne,lock⟩
    · have bank := view_bank tr
      have fields := bank.fields dec init reach mode ord saved
      have b := bank.board dec init reach tr.pc later settled seat
      have got := fields.lock_now b.cast (freshOff dec init reach b (bank _ (by decide)))
        (field_now known) ((winner_at tr.mem).trans blank) read busy
      apply counted got
      have yes : ["死亡","沟通"].all (fun k => (grant Round.program.schema 0 .now k).isSome) = true :=
        by decide +kernel
      intro mark mem
      obtain ⟨_,see⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp yes _ mem)
      rw [any_view tr.mem,window see]
    rw [still_set known lock.names ((winner_at tr.mem).trans look) ne read];exact lock
  exact locked.announce (Real.cast dec init) auth rfl (m:=m) ev line
    (by rw [prior];exact Markers.sync_at dec init ll seat reach)

theorem split_win (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") (seat : v.seat ∈ who) (reach : Reach Round.program root t)
    (tr : Transit t u l n row guard out) (rest : Reach Round.program t z)
    (h : FromStep t n l ms env mid raw old post wire)
    (inside : m ∈ old) (ev : canon ("终局",m.args) = r.msg) (prior : r.prior = Received t v.seat)
    (same : r.post = r.prior) (phase : r.prior.phase = "轮末")
    (key : n.node.key = "分流") (blank : n.node.effect.pre.isEmpty = true)
    (form : sameE n.node.effect.messages (Finale.finishMsg Round.winNow) = true) :
    Origins.LettersOK (observed z q v) (exactScope s g d) r := by
  have run := h.read
  rw [sameE_eq form,at_split h blank] at run
  obtain ⟨wins,read,busy,line⟩ := announced run h.decoded inside
  have pc := tr.pc.trans (congrArg pcAt key)
  have mode := rootMode dec init ll
  obtain ⟨xs,auth,saved,_⟩ := during init.1 mode reach pc (by decide) rest q v
  have fields := (view_bank tr).fields dec init reach mode (List.mem_filter.mp auth).1 saved
  have present := saved_off dec init seat reach pc fields
    (by rw [any_view tr.mem];exact window (t:=seqT Finale.recordT) (by decide +kernel))
  have no := vacant_exact init.1 reach (off_tail init.1 reach _ pc (by decide))
  have values := fields.winners (Real.cast dec init) present ((winner_at tr.mem).trans no) read busy
  apply ordinary_yes (Real.cast dec init) auth phase same
  rw [← ev,line _ values,prior]
  exact congrArg (fun x => ("终局",x)) (sorted_filter (fun k => !(excluded g.p.x xs (off s g d (Received t v.seat))).contains k))

def endArcs (n : Node) (guard : E) : Rule.Space.Cost.Target → Bool
  | .jump k => !endingKeys.contains k ||
    (endingKeys.contains n.key && stableField n "phase") ||
    singleWrite n "phase" (txt "轮末") ||
    (singleWrite n "phase" Friendly.sixPhase && sameE guard (gate6 true)) ||
    (Phase.ready n && containsWrite n.effect.patch "phase" Phase.tailValue &&
      sameE guard (both (Casting.empty Phase.win) Stock.anyDemand))
  | _ => true

theorem end_paths : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => endArcs n e.1 (target e.2))) = true := by decide +kernel

theorem ending_clock (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt k) (end_ : k ∈ endingKeys) :
    t.now.lookup "phase" = some (.key "文本" "轮末") := by
  induction reach generalizing k with
  | initial =>
    have eq := same_pc ((Finale.initial_control init).2.symm.trans pc)
    subst k;exact False.elim ((by decide : "首队长" ∉ endingKeys) end_)
  | extend prev edge ih =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have check := List.all_eq_true.mp (List.all_eq_true.mp end_paths _ e.mem) (g,out) e.entry
    rw [e.jump pc] at check
    simp only [endArcs,List.contains_iff_mem.mpr end_,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at check
    rcases check with ((⟨old,stable⟩|direct)|⟨six,test⟩)|⟨⟨ready,w⟩,test⟩
    · exact (e.unchanged stable).trans (ih e.pc old)
    · obtain ⟨_,run,look⟩ := e.write direct
      rw [txt,E.key,eval.eq_1] at run
      cases run;exact look
    · exact sixth_out e six test
    have hit := e.guard
    rw [sameE_eq test] at hit
    obtain ⟨empty,stop⟩ := checked_both hit
    exact tail_fields e ready w empty stop

theorem silent_case {c : Context} (other : r.prior.phase ∉ ["轮末","6","9"]) :
    Origins.LettersOK c (exactScope s g d) r := by
  simp at other
  simp [Origins.LettersOK,other]

theorem terminal (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") (seat : v.seat ∈ who) (reach : Reach Round.program root t)
    (tr : Transit t u l n row guard out) (rest : Reach Round.program t z)
    (h : FromStep t n l ms env mid raw old post wire)
    (mem : r ∈ slice t v.seat ms) (kind : r.kind = "终局") :
    Origins.LettersOK (observed z q v) (exactScope s g d) r := by
  have relevant : Action.relevant r.msg = true := by
    unfold Read.kind at kind
    rw [Action.relevant,kind];rfl
  obtain ⟨allowed,m,inside,_,name,ev⟩ := Tagged.receipt init.1 reach h mem relevant
  rw [kind] at name allowed
  rw [name] at ev
  have prior := terminal_prior init.1 reach h mem kind inside name
  have clock := panel_phase init.1 reach seat (intact_origin dec init)
  rw [← prior] at clock
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp final_nodes _ h.node)).1
  simp only [finalNode,allowed,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.contains_iff_mem] at test
  rcases test with (late|⟨⟨key,blank⟩,form⟩)|⟨⟨⟨⟨later,late⟩,settled⟩,ready⟩,form⟩
  · obtain ⟨phase,at_,eq⟩ := decision_phase init.1 reach tr.pc late
    have e := (V.key.inj (Option.some.inj (clock.symm.trans eq))).2
    apply silent_case
    rw [e]
    exact (by decide : ∀ k ∈ afterNames, k ∉ ["轮末","6","9"]) _ at_
  · have same : r.post = r.prior := by
      obtain ⟨_,_,_,_,rfl⟩ := (records_iff _ _ _ _).mp mem
      simp only [Read.kind] at kind
      simp [Panel.step,kind]
    have actual := ending_clock init.1 reach tr.pc (by rw [key];decide)
    exact split_win dec init ll seat reach tr rest h inside ev prior same
      (V.key.inj (Option.some.inj (clock.symm.trans actual))).2 key blank form
  exact tail_win dec init ll seat reach tr rest h inside ev prior
    (by simpa using later) (by simpa using late) (by simpa using settled) ready form

end Joint.ModuleSupport.Letters
