import Protagonist.ModuleNoticeSent
import Protagonist.ModuleRoundRelay

/-! 妹妹内调必有原妹妹，且内调卡任何能力号均不会来自妹妹本人。 -/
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


theorem inner_graph :
    ∀ k ∈ activeRegion, k = "拒绝判定" ∨ ∀ x ∈ Friendly.Evidence.incoming k,
      x.key ∈ activeRegion ∧ ("activeUse" ∉ changes x ∨ x.key = "拒绝判定") := by
  decide +kernel

theorem brought {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) :
    ∀ k, s.pc = pcAt k → k ∈ activeRegion → Gift.Valid s (Grant root) := by
  induction pre with
  | initial =>
    intro k pc mem
    rw [initial_pc init] at pc
    have eq : "首队长" = k := by cases pc; rfl
    subst k
    exact False.elim ((by decide : "首队长" ∉ activeRegion) mem)
  | extend prior edge ih =>
    intro k pc dest
    rcases inner_graph k dest with rfl|inside
    · exact sources init (.extend prior edge) pc
    obtain ⟨n,_,_,_,e⟩ := transit Invariant.installed_verify init prior edge
    obtain ⟨yes,fixed⟩ := inside _ (incoming_of e pc)
    exact response_or_keep e.run e.bound e.mem fixed (ih _ e.pc yes)

theorem always_other {tail}
    (ok : Gift.Valid s Gift.Safe)
    (was : ∃ data, s.now.lookup "activeUse" = some (.just (.pair sister data)))
    (run : eval Round.program.library (atPoint s 205) env relay = .ok ((holder key).pair tail)) :
    key.1 ≠ "妹妹" := by
  intro self
  rcases lookup_origin run with none|⟨q,tag,query,⟨o⟩⟩
  · simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,
      eval.eq_1,eval.eq_5,Friend.holder,self] at none
    have impossible : "" = "妹妹" := (V.key.inj (V.pair.inj (V.pair.inj (Except.ok.inj none)).1).1).2
    contradiction
  rw [asDelegate] at query
  obtain ⟨owner,optional,shape,_,q'⟩ := joined query
  rw [eval.eq_4] at q'
  obtain ⟨chosen,item,eq⟩ := ok_bind q'
  cases eq
  subst q
  have matching := delegation o
  rw [matching,← (V.pair.inj o.value).1] at item
  obtain ⟨a,_,eq,read,_⟩ := joined item
  have first : a = .key "卡" "妹妹" := by rw [← self];exact (V.pair.inj eq).1.symm
  rw [first] at read
  obtain ⟨alt,h⟩ := sister_text read
  obtain ⟨d,seen⟩ := was
  obtain ⟨z,late,p,info,_,name,tail,ne,args⟩ := ok _ seen d rfl
  rw [info,args] at seen
  have access : grant Round.program.schema 205 .now "activeUse" = some (.opt useT) := by decide +kernel
  have same : (atPoint s 205).now.lookup "activeUse" = s.now.lookup "activeUse" := visible_lookup access _
  have activeEval : eval Round.program.library (atPoint s 205) alt Friendly.active = .ok
      (.pair sister (.pair z (.pair late (.many .seq Casting.textT (.key "文本" name :: tail))))) := by
    rw [Friendly.active,Casting.get,eval.eq_5,f,eval.eq_3,readAt,same,seen]
    simp only [emptyUse,Casting.card,Deal.area,txt,E.key,Round.args0,E.empty,E.n,E.pair,eval.eq_1,eval.eq_5]
    rfl
  simp [param,argAt,params,Casting.get,nth,E.n,E.second,txt,E.key,eval.eq_1,eval.eq_4,eval.eq_5,
    activeEval,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply] at h
  exact ne h


open Delta
variable {v : Joint.View} {after : State}

theorem inner_case (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "友好声明") (point : n.node.point = 205) :
    Origins.IdentityOK (observed t q v) (exactScope seed g d) d u := by
  obtain ⟨key,tail,args,held,msg⟩ := StartRound.relay_back init read kind point
  obtain ⟨_,_,_,e⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  have node : n.node = Friendly.Evidence.slot 10 := by
    have hit : n.node ∈ Round.program.nodes.filter (·.point == 205) :=
      List.mem_filter.mpr ⟨e.mem,beq_iff_eq.mpr point⟩
    change n.node ∈ [Friendly.Evidence.slot 10] at hit
    exact List.mem_singleton.mp hit
  have pc : s.pc = pcAt "妹妹内调" := by rw [e.pc,node];rfl
  obtain ⟨d',seen⟩ := at_inner Invariant.installed_verify init.1 read.prev pc
  have known := brought init.1 read.prev _ pc (by decide) _ seen
  have present : "妹妹" ∈ (exactScope seed g d).names :=
    Grant.actor dec init (key:=("妹妹",1)) known (by decide)
  have other := always_other (live_safe init.1 read.prev _ pc (by decide)) ⟨_,seen⟩
    (inner_entry e.run e.bound node _ held)
  have text : u.msg = ("友好声明",key.1 :: toString key.2 :: args) := by
    rw [← read.args,read.name,kind,msg];rfl
  rw [Origins.IdentityOK,text]
  simp only [List.contains_iff_mem.mpr present,beq_eq_false_iff_ne.mpr other,Bool.not_true,
    Bool.false_or,Bool.and_false,Bool.false_eq_true,if_false]


end Joint.ModuleSupport.Notice.Use
