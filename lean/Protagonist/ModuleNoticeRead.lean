import Protagonist.ModuleNoticeActive

/-! 整史中任意授权公告的原始来源，包含与公开 X 标题相对应的首次与追加判据。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


structure ReadAt (root t : State) (seat : String) (u : Read) (s after : State) (n : Normal)
    (l : Label) (ms : List Message) (env : Row) (mid : Snapshot) (raw : V) (old : List Message)
    (post : Snapshot) (wire : V) (m : Message) : Prop where
  prev : Reach Round.program root s
  norm : normalize Round.program s = .ok (some n)
  lab : l ∈ n.labels
  execute : Rule.Machine.execute Round.program s n l = .ok after
  sent : EffectSupport.published s n l.values = .ok ms
  mem : u ∈ slice s seat ms
  next : Reach Round.program after t
  origin : FromStep s n l ms env mid raw old post wire
  pos : Tagged.allowed n.node.point u.kind = true
  inside : m ∈ old
  access : seat ∈ m.audience
  name : m.kind = u.kind
  args : canon (m.kind,m.args) = u.msg

theorem locate_read (init : Start q (d.json seed g) root)
    (use : ActualRead root t a u) (relevant : Action.relevant u.msg = true) :
    ∃ s after n l ms env mid raw old post wire m,
      ReadAt root t a u s after n l ms env mid raw old post wire m := by
  obtain ⟨s,after,n,l,ms,prev,norm,lab,run,sent,mem,next⟩ := use
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev norm lab sent
  obtain ⟨pos,m,member,access,name,eq⟩ := Tagged.receipt init.1 prev h mem relevant
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,m,prev,norm,lab,run,sent,mem,next,h,pos,member,access,name,eq⟩

theorem read_first (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (use : ActualRead root t a u) (msg : u.msg = ("X",[title])) :
    seed.m = "WM" ∧ g.p.x.head?.bind (ModuleSupport.titleOf seed.m) = some title := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,m,r⟩ := locate_read init use (by rw [msg]; rfl)
  have kind : u.kind = "X" := congrArg Prod.fst msg
  have pos := r.pos
  rw [kind] at pos
  have eq := r.args.trans msg
  rw [r.name,kind] at eq
  exact reward dec init r.prev r.norm r.origin (beq_iff_eq.mp pos) r.inside
    (r.name.trans kind) (congrArg Prod.snd eq)

theorem read_second (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (use : ActualRead root t a u) (msg : u.msg = ("公开X",[title])) :
    (g.p.x.any fun k => ModuleSupport.titleOf seed.m k == some title) = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,m,r⟩ := locate_read init use (by rw [msg]; rfl)
  have kind : u.kind = "公开X" := congrArg Prod.fst msg
  have pos := r.pos
  rw [kind] at pos
  have eq := r.args.trans msg
  rw [r.name,kind] at eq
  exact observed_other dec init r.prev r.norm r.origin r.lab (beq_iff_eq.mp pos) r.inside
    (r.name.trans kind) (congrArg Prod.snd eq)

end Joint.ModuleSupport.Notice
