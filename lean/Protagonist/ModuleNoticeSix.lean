import Protagonist.ModuleNoticeSent

/-! 第六阶段声明的两侧都没有第五阶段读点。 -/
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

theorem six_not_five (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (point : n.node.point = 200) : u.prior.phase ≠ "5" := by
  obtain ⟨rfl,_⟩ := direct_at dec init seat read (by rw [point];decide)
  obtain ⟨_,_,_,e⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  have node : n.node = Friendly.Evidence.slot 0 := by
    have hit : n.node ∈ Round.program.nodes.filter (·.point == 200) :=
      List.mem_filter.mpr ⟨e.mem,beq_iff_eq.mpr point⟩
    change n.node ∈ [Friendly.Evidence.slot 0] at hit
    exact List.mem_singleton.mp hit
  have pc : s.pc = pcAt "六友好" := by rw [e.pc,node];rfl
  have six := Rule.Progress.at_six Invariant.installed_verify init.1 read.prev pc
  have safe := intact_origin dec init
  intro five
  rcases prior_side dec init seat read with prior|prior
  · have date := (received_time init.1 (start_log init) read.prev seat safe).2.2
    rw [← prior,five,six] at date
    simp at date
  have reach := Reach.extend read.prev (edge_iff.mpr ⟨_,read.norm,read.lab,read.execute⟩)
  have date := (received_time init.1 (start_log init) reach seat safe).2.2
  rw [← prior,five] at date
  obtain ⟨_,write,out⟩ := patch_at read.origin read.execute (k:="phase") (x:=sixPhase)
    (by rw [node];exact .head _)
  rw [date] at out;cases out
  rcases Rule.Progress.or_cond write with ⟨_,ending⟩ | ⟨_,same⟩
  · rcases Rule.Progress.or_cond ending with ⟨_,last⟩|⟨_,last⟩ <;>
      simp [txt,E.key,eval.eq_1,Pure.pure,Except.pure] at last
  · have access : grant Round.program.schema 310 .now "phase" = some Casting.textT := by decide +kernel
    have seen : (Source.view (snapshot s)).now.lookup "phase" = _ := (visible_lookup access _).trans six
    rw [field_now seen] at same; simp at same

theorem six_case (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "友好声明") (point : n.node.point = 200) :
    Origins.IdentityOK (observed t q v) (exactScope seed g d) d u := by
  have six := six_not_five dec init seat read point
  have text : u.msg = ("友好声明",u.msg.2) :=
    Prod.ext kind rfl
  rw [Origins.IdentityOK,text]
  cases u.msg.2 with
  | nil => trivial
  | cons a rest =>
    cases rest with
    | nil => trivial
    | cons k args => simp only [beq_eq_false_iff_ne.mpr six,Bool.false_and,Bool.false_eq_true,if_false]


end Joint.ModuleSupport.Notice.Use
