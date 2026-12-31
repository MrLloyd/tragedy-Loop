import Protagonist.ModuleUseSide

/-! 203 号最初称谓与实际授权通知同位，临时工加友即使同批改变当前身份仍按源侧验收。 -/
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

def TrueTitle (seed : Seed) (g : Input) (d : Digits) (ctx : Context) (u : Read) (a k : String) :=
  Real.host a ∈ g.names ∧
    reveals (exactScope seed g d) (screen seed g ctx u a) a k
      ((exactScope seed g d).current (screen seed g ctx u a) a (Real.slot g d a)) = true

def PairOK (c : Context) (seed : Seed) (g : Input) (d : Digits) (u : Read) :=
  (∃ a k, u.msg = ("揭示",[a,k])) ∧ Origins.IdentityOK c (exactScope seed g d) d u

theorem true_pair {ctx : Context} (dec : Decoded seed g cap i d)
    (init : Start q (d.json seed g) root)
    (msg : u.msg = ("揭示",[a,k])) (yes : TrueTitle seed g d ctx u a k) :
    PairOK ctx seed g d u := by
  refine ⟨⟨_,_,msg⟩,?_⟩
  rw [Origins.IdentityOK,msg]
  have test := List.contains_iff_mem.mpr (Real.listed dec init yes.1)
  simp only [test,if_true]
  exact ⟨_,by rw [Origins.slot_one (Real.cast dec init) yes.1];rfl,yes.2⟩

theorem claimed (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "揭示") (nonFS : q.header.m ≠ "FS") (point : n.node.point = 203) :
    PairOK (observed t q v) seed g d u := by
  obtain ⟨test,record,shape⟩ := actual_reveal read.origin point read.inside (read.name.trans kind)
  have pc := (at_203 init.1 read.prev read.norm read.origin point).1
  have treated := (at_203 init.1 read.prev read.norm read.origin point).2
  rw [treated] at test record
  have b := Real.board_at dec init read.prev pc (by decide) (by decide) seat (all_visible s)
  obtain ⟨key,yes,z,later,ps,a,got,who⟩ := selected_person dec init read.prev pc test
  obtain ⟨name,args,actual⟩ := title_at dec init b who record
  have message : u.msg = ("揭示",[a,name]) := by
    rw [← read.args,read.name,kind,args]
    rfl
  rcases actual with ⟨mem,eq⟩ | ⟨fake,mode,eq⟩
  · have chosen := Real.listed dec init mem
    have postSeen := Reach.extend read.prev (edge_iff.mpr ⟨n,read.norm,read.lab,read.execute⟩)
    have stock := Supplies.reachable init.1 postSeen seat (intact_origin dec init)
    have atStep : Stamped (Source.view mid) key z later ps := treated.symm ▸ got
    obtain ⟨moves,due⟩ := submitted_at init.1 read.prev read.norm read.origin point read.execute
      atStep yes b.sync stock
    have fixed := fixed_fields init read.prev read.norm read.origin point read.execute b moves yes atStep
    apply true_pair dec init message
    refine ⟨mem,?_⟩
    have side := selected_side dec init seat read kind nonFS shape due chosen who.2.1
    rw [reveals,Bool.or_eq_true]
    left
    rw [beq_iff_eq,eq]
    rcases side with prior|⟨next,aligned⟩
    · rw [prior]
    · rw [next]
      exact (fixed.current b.sync stock b.sites
        (Sites.reachable init.1 postSeen seat (intact_origin dec init)) b.stock
        (reachable_stock init.1 postSeen) _ _ aligned.1 aligned.2).symm
  · refine ⟨⟨_,_,message⟩,?_⟩
    rw [Origins.IdentityOK,message]
    simp only [List.contains_iff_mem,fake,if_false]
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr mode,beq_iff_eq.mpr eq⟩

end Joint.ModuleSupport.Notice.Use
