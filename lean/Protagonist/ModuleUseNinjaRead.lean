import Protagonist.ModuleUseNinja

/-! 由 207 的同一个真实选择反查姓名、在场、当前身份与替名资格。 -/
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

theorem ninja_allowed {p : Scope} {b : Panel} {x : Slot}
    (ninja : p.current b a x = "忍者") (live : b.live a = true) (allowed : Alternate p k) :
    reveals p b a k (p.current b a x) = true := by
  rw [reveals,ninja]
  rcases allowed with eq|⟨off,fromTable⟩
  · rw [eq,beq_self_eq_true,Bool.true_or]
  · simp only [beq_self_eq_true,live,bne_iff_ne.mpr off,fromTable,Bool.true_and,Bool.or_true]

theorem ninja_same {b : String} (board : Board seed g d s.now p snap)
    (init : Start q (d.json seed g) root) (dec : Decoded seed g cap i d)
    (pre : Reach Round.program root s)
    (ok : eval Round.program.library snap [] ninja = .ok (.b true))
    (name : eval Round.program.library snap [] disclosureName = .ok (.key "文本" b)) :
    Real.host b ∈ g.names ∧ p.live b = true ∧
      (exactScope seed g d).current p b (Real.slot g d b) = "忍者" := by
  obtain ⟨active,role⟩ := and_yes (and_yes ok).2
  obtain ⟨a,look,living⟩ := live_reference board init pre ⟨_,_,rfl,rfl,rfl⟩ active
  have member := (board.sites.listed dec init pre).active living
  have valid := Real.listed dec init member
  cases disclosed_name name look valid
  refine ⟨member,(List.mem_filter.mp living).2,?_⟩
  obtain ⟨_,value,expected⟩ := Rule.Progress.equal_values (and_yes role).1
  rw [Casting.role,E.key,eval.eq_1] at expected;cases expected
  rcases Rule.Progress.or_cond value with ⟨_,fake⟩|⟨_,true_⟩
  · rcases Rule.Progress.or_cond fake with ⟨_,bad⟩|⟨_,bad⟩ <;>
      rw [Casting.role,E.key,eval.eq_1] at bad <;>
      exact False.elim ((show ¬_ from by decide) (V.key.inj (Except.ok.inj bad)).2)
  · exact (V.key.inj (Except.ok.inj ((board.current member valid look).symm.trans true_))).2

theorem ninja_message (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "揭示") (nonFS : q.header.m ≠ "FS") (point : n.node.point = 207) :
    PairOK (observed t q v) seed g d u := by
  obtain ⟨rfl,board⟩ := direct_at dec init seat read (by rw [point];decide)
  obtain ⟨_,_,_,tr⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  have only : n.node ∈ Round.program.nodes.filter (·.point == 207) :=
    List.mem_filter.mpr ⟨read.origin.node,beq_iff_eq.mpr point⟩
  change n.node ∈ [Rule.Progress.row "忍者替换" 0] at only
  have node := List.mem_singleton.mp only
  have pc := tr.pc
  rw [node] at pc
  have active := ninja_at init read.prev pc
  have full := (Invariant.reachable_layout init.1 read.prev).1
  obtain ⟨a,k,name,said,oldArgs⟩ := (ninja_mark read.origin full point read.execute seat).1
  obtain ⟨out,proposal,found⟩ := named_alternative init read point said
  have valid := alternate_at dec init read.prev (show InitialLink Round.program.library from rfl)
    proposal found
  obtain ⟨x,_,_,_,rfl⟩ := selected_real init read (aud:=History.author)
    (menu:=Friendly.ninjaMenu) (by rw [node];rfl)
  have rawName : eval Round.program.library (Source.view (snapshot s)) [] disclosureName =
      .ok (.key "文本" a) :=
    (SameBatch.omission _ _ "输入" x [] disclosureName (by decide +kernel) []).symm.trans name
  obtain ⟨member,live,actual⟩ := ninja_same board init dec read.prev active rawName
  have msg := read.inside
  rw [oldArgs,List.mem_singleton] at msg
  refine true_pair (a:=a) (k:=k) dec init (by rw [← read.args,msg];rfl) ⟨member,?_⟩
  have legal : n.node.point ∈ intactSites := by rw [point];decide
  rw [plain_step dec init seat read legal kind nonFS]
  have stable := intact_step dec init seat read legal
  exact ninja_allowed ((stable.current _ _).trans actual) ((stable.live a).trans live) valid

end Joint.ModuleSupport.Notice.Use
