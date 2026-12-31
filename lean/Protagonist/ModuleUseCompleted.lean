import Protagonist.ModuleUseEnd

/-! 218 号只有存活的密钥与巫师能发出揭示，读取本次完成步骤的真实使用者和当前身份。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta
variable {v : Joint.View} {after : State}

def directAt := [80,200,201,205,207,218]

theorem direct_nodes : Round.program.nodes.all (fun n =>
    !directAt.contains n.point || (n.effect.pre.isEmpty && !beforeReset.contains n.key &&
    !Plot.awaySites.contains n.key)) = true := by decide +kernel

theorem direct_at (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (point : n.node.point ∈ directAt) :
    mid = snapshot s ∧ Board seed g d s.now (Received s v.seat) (Source.view mid) := by
  have known := List.all_eq_true.mp direct_nodes _ read.origin.node
  simp only [List.contains_iff_mem.mpr point,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    List.isEmpty_iff,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem] at known
  obtain ⟨_,pre,put⟩ := read.origin.before
  rw [known.1.1] at pre;cases pre
  change Except.ok (snapshot s) = _ at put; cases put
  obtain ⟨_,_,_,tr⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  exact ⟨rfl,Real.board_at dec init read.prev tr.pc known.1.2 known.2 seat (all_visible s)⟩

theorem live_reference (b : Board seed g d s.now p snap)
    (init : Start q (d.json seed g) root) (pre : Reach Round.program root s)
    (link : LiveLink lib) {arg : E} (test : eval lib snap env (Stock.isLive arg) = .ok (.b true)) :
    ∃ a, eval lib snap env arg = .ok (.key "卡" a) ∧ a ∈ p.living := by
  obtain ⟨ys,src,perm⟩ := b.people init pre link env
  rw [Stock.isLive,E.has,eval.eq_5,src] at test
  obtain ⟨_,hit,mem⟩ := ok_bind (show (eval lib snap env arg >>= fun z =>
    Binary.member.apply (.many .seq cardT (ys.map (V.key "卡"))) z) = .ok (.b true) from test)
  obtain ⟨a,yes,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (V.b.inj (Except.ok.inj mem)))
  exact ⟨a,hit,perm.subset yes⟩

theorem alive_end (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 218) (mem : m ∈ old) :
    eval Round.program.library (Source.view mid) env (Stock.isLive Friendly.actor) = .ok (.b true) := by
  have shape := List.all_eq_true.mp completion_nodes _ h.node
  simp only [point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at shape
  have run := h.read
  rw [Rule.Source.actual_view h.node,sameE_eq shape.1,Friendly.completionMessage,
    Friendly.revealTrigger,either] at run
  rcases Rule.Progress.or_cond run with ⟨trigger,_⟩|⟨_,silent⟩
  · rcases Rule.Progress.or_cond trigger with ⟨key,_⟩|⟨_,sorcerer⟩
    · exact (and_yes key).1
    · exact (and_yes sorcerer).1
  · rw [Flow.silent,E.empty,eval.eq_1] at silent
    cases silent
    have nil : old = [] := (Except.ok.inj h.decoded).symm
    rw [nil] at mem
    contradiction

theorem completed (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "揭示") (nonFS : q.header.m ≠ "FS") (point : n.node.point = 218) :
    PairOK (observed t q v) seed g d u := by
  have b := (direct_at dec init seat read (by rw [point];decide)).2
  obtain ⟨a,actor,live⟩ := live_reference b init read.prev ⟨_,_,rfl,rfl,rfl⟩
    (alive_end read.origin point read.inside)
  have member := (b.sites.listed dec init read.prev).active live
  have full := (Invariant.reachable_layout init.1 read.prev).1
  have msg := read.inside
  rcases (completion_mark read.origin full point read.execute seat).1 with
    nil|⟨name,k,who,role,made⟩
  · rw [nil] at msg; contradiction
  rw [Deal.text,Death.eval_at_un _ actor] at who;cases who
  rw [useRole,b.current member (Real.listed dec init member) actor] at role;cases role
  rw [made,List.mem_singleton] at msg
  have valid : n.node.point ∈ intactSites := by rw [point];decide
  refine true_pair (a:=a) (k:=(exactScope seed g d).current (Received s v.seat) a (Real.slot g d a))
    dec init (by rw [← read.args,msg];rfl) ⟨member,?_⟩
  rw [reveals,plain_step dec init seat read valid kind nonFS, (intact_step dec init seat read valid).current,
    beq_self_eq_true,Bool.true_or]

end Joint.ModuleSupport.Notice.Use
