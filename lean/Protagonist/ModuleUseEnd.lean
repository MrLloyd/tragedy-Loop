import Protagonist.ModuleUseUntouched
import Protagonist.ModulePlacedDeathActual
import Protagonist.ModulePlacedMove

/-! 轮末与死时的两参数揭示保持。80 号从当前实际节点提取同一批的授权正文，不要求后续段已封闭。 -/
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

theorem death (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (loaded : ∃ p, Make.loadSlots seed.m p = .ok g.p)
    (kind : u.kind = "揭示") (point : n.node.point ∈ KeyDeath.points) :
    PairOK (observed t q v) seed g d u := by
  obtain ⟨a,k,eq,assigned,_,_,current⟩ := KeyDeath.actual_notice dec init loaded read.prev
    read.origin point read.execute read.inside (read.name.trans kind)
  refine true_pair (a:=a) (k:=k) dec init (by rw [←read.args,eq];rfl) ⟨assigned,?_⟩
  rw [reveals,current,beq_self_eq_true,Bool.true_or]

theorem from_final (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (point : n.node.point = 80) :
    ∃ e, AtEnd root v.seat e s env raw old := by
  obtain ⟨_,_,_,tr⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  have one : Round.program.nodes.filter (·.point == 80) = [Rule.Progress.row "轮末" 0] := rfl
  have known : n.node ∈ Round.program.nodes.filter (·.point == 80) :=
    List.mem_filter.mpr ⟨tr.mem,beq_iff_eq.mpr point⟩
  rw [one,List.mem_singleton] at known
  have pc := tr.pc
  rw [known] at pc
  let batch := slice s v.seat ms
  let e : Section := ⟨{u with post := Received s v.seat},batch,none⟩
  refine ⟨e,read.prev,pc,seat,rfl,?_,read.origin.decoded,?_⟩
  · obtain ⟨_,pre,put⟩ := read.origin.before
    have empty : n.node.effect.pre = [] := by rw [known];rfl
    rw [empty] at pre; cases pre
    change Except.ok (snapshot s) = _ at put;cases put
    have eval := read.origin.read
    rw [known] at eval
    exact eval
  intro r label
  have rel : Action.relevant r = true := by rcases label with e|e <;> rw [Action.relevant,e] <;> rfl
  rw [← (Action.published read.origin.decoded read.origin.publish read.origin.published v.seat).1]
  exact projected_iff (s:=s) rel

theorem friend (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "揭示") (nonFS : q.header.m ≠ "FS") (point : n.node.point = 80) :
    PairOK (observed t q v) seed g d u := by
  obtain ⟨e,atEnd⟩ := from_final init seat read point
  obtain ⟨ys,tail,partition,full,other,_⟩ := atEnd.lines dec init
  have mem := read.inside
  rw [partition,List.mem_append] at mem
  rcases mem with first|last
  · obtain ⟨a,member,eq⟩ := List.mem_map.mp first
    obtain ⟨dead,role⟩ := (full a).mp member
    have name := ((atEnd.board dec init).sites.listed dec init read.prev).2 _ dead
    refine true_pair (a:=a) (k:="亲友") dec init (by rw [← read.args,← eq];rfl) ⟨name,?_⟩
    have valid : n.node.point ∈ intactSites := by rw [point];decide
    rw [reveals,plain_step dec init seat read valid kind nonFS, (intact_step dec init seat read valid).current]
    rw [isFriend,atEnd.post] at role
    rw [beq_iff_eq.mp role,beq_self_eq_true,Bool.true_or]
  · have name := read.name.trans kind
    rcases other _ last with rfl|bad
    · exact False.elim ((by decide : "失败" ≠ "揭示") name)
    · rw [name] at bad;contradiction

end Joint.ModuleSupport.Notice.Use
