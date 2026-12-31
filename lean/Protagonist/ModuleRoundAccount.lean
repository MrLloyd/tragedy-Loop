import Protagonist.ModuleRoundOption
import Protagonist.ModuleRoundCards

/-! 把轮初每次 60 号实际提交记作一个规则键和版图区。61 号才把键写入 openDone，
    因此前缀恰好停在两步之间时保留刚提交的键。此前轮次的 openDone 可以非空。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}

variable {aKey zone person : String} {tableRow actor : V}


variable {c : Context} {p : Scope} {size : Nat} {pick : Option String}
  {jobs : List (String × String)} {guard : E} {dest : Exit}

def Recorded (s : State) (key : String) :=
  V.key "文本" key ∈ Invariant.items s.now "openDone" ∨
    s.pc = pcAt "轮初附身尾" ∧ s.now.lookup "openingKey" = some (.key "文本" key)

structure Register (c : Context) (p : Scope) (e : Section)
    (jobs : List (String × String)) : Prop where
  unique : (jobs.map Prod.fst).Nodup
  source : ∀ j ∈ jobs, Stamp c p e j.1 j.2

def Accounts (c : Context) (p : Scope) (e : Section) (s : State)
    (size : Nat) (pick : Option String) :=
  ∃ jobs : List (String × String), Register c p e jobs ∧
    Placed s.now size pick (jobs.map Prod.snd) ∧
    (∀ key ∈ jobs.map Prod.fst, Recorded s key) ∧
    (s.pc = pcAt "轮初附身提交" → ∃ key area,
      Stamp c p e key area ∧ key ∉ jobs.map Prod.fst ∧
      s.now.lookup "openingKey" = some (.key "文本" key) ∧
      s.now.lookup "attachment" = some (placesOf [.key "位置" area]))

theorem account_graph : program.nodes.all fun n => !laterKeys.contains n.key ||
    (stableField n "loop" &&
     (n.key == "轮初附身提交" || stableField n "attached") &&
     (n.key == "轮初附身尾" || stableField n "openDone") &&
     n.effect.exits.all fun q => match target q.2 with
       | .jump k => (k != "轮初附身提交" || n.key == "轮初任意") &&
          (n.key != "轮初附身提交" || k == "轮初附身尾")
       | _ => true) := by decide +kernel

theorem account_edges (leg : Transit s u l n env guard dest) (mem : n.node.key ∈ laterKeys)
    (post : u.pc = pcAt k) :
    loopN u = loopN s ∧ (n.node.key ≠ "轮初附身提交" →
      u.now.lookup "attached" = s.now.lookup "attached") ∧
    (n.node.key ≠ "轮初附身尾" → u.now.lookup "openDone" = s.now.lookup "openDone") ∧
    (k = "轮初附身提交" → n.node.key = "轮初任意") ∧
    (n.node.key = "轮初附身提交" → k = "轮初附身尾") := by
  have row := List.all_eq_true.mp account_graph _ leg.mem
  simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
  have entry := List.all_eq_true.mp row.2 _ leg.entry
  rw [leg.jump post] at entry
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at entry
  refine ⟨?_,fun ne => leg.unchanged ?_,fun ne => leg.unchanged ?_,?_,?_⟩
  · simp only [loopN,Invariant.nat,leg.unchanged row.1.1.1]
  · simpa [ne] using row.1.1.2
  · simpa [ne] using row.1.2
  · exact fun eq => entry.1.resolve_left (fun ne => ne eq)
  · exact fun eq => entry.2.resolve_left (fun ne => ne eq)

theorem record_next (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (leg : Transit s u l n env guard dest)
    (preserve : n.node.key ≠ "轮初附身尾" → u.now.lookup "openDone" = s.now.lookup "openDone")
    (held : Recorded s aKey) : Recorded u aKey := by
  left
  by_cases atTail : n.node.key = "轮初附身尾"
  · have full := (Invariant.reachable_layout init prev).1
    obtain ⟨_,read,ty⟩ := state_read full (key:="openDone") (pt:=0) (t:=seqT Casting.textT)
      (by decide +kernel)
    obtain ⟨xs,rfl,_⟩ := typed_many ty
    obtain ⟨_,key,_⟩ := state_read full (key:="openingKey") (pt:=0) (t:=Casting.textT) (by decide +kernel)
    have pc := leg.pc
    rw [atTail] at pc
    have done := leg.store_host pc read key
    rw [Invariant.items,done]
    rcases held with m|⟨_,value⟩
    · rw [Invariant.items,read] at m
      exact List.mem_append_left _ m
    · cases Option.some.inj (key.symm.trans value)
      exact List.mem_append_right _ (.head _)
  have old := held.resolve_right fun h => atTail (same_pc (leg.pc.symm.trans h.1))
  rw [Invariant.items,preserve atTail]
  exact old



theorem Register.append (h : Register c p e jobs)
    (stamp : Stamp c p e k zone) (fresh : k ∉ jobs.map Prod.fst) :
    Register c p e (jobs ++ [(k,zone)]) := by
  constructor
  · rw [List.map_append,List.map_cons,List.map_nil]
    apply List.pairwise_append.mpr
    refine ⟨h.unique,by simp,?_⟩
    intro a mem b here
    cases List.mem_singleton.mp here
    exact fun eq => fresh (by rw [← (show a = k from eq)];exact mem)
  · intro pair mem
    rcases List.mem_append.mp mem with m|m
    · exact h.source _ m
    · cases List.mem_singleton.mp m
      exact stamp

theorem account_step (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (act : ActualStep s u n l ms)
    (leg : Transit s u l n env guard dest) (mem : n.node.key ∈ laterKeys)
    (post : u.pc = pcAt k) (seat : v.seat ∈ who) (rest : Reach program s t)
    (other : q.header.m ≠ "FS") (cycle : e.start.post.cycle = loopN s)
    (prior : Accounts (observed t q v) (exactScope z g d) e s size pick) :
    Accounts (observed t q v) (exactScope z g d) e u size pick := by
  obtain ⟨_,keep,stable,fromMenu,toTail⟩ := account_edges leg mem post
  obtain ⟨jobs,valid,written,logged,pending⟩ := prior
  by_cases atCommit : n.node.key = "轮初附身提交"
  · have pc := leg.pc
    rw [atCommit] at pc
    obtain ⟨key,area,stamp,fresh,tag,attachment⟩ := pending pc
    have dest : u.pc = pcAt "轮初附身尾" := by rw [post,toTail atCommit]
    have held := (leg.keep_host pc (by decide)).1.trans tag
    have added := append_places init.1 ⟨prev,_,_,_,act,atCommit⟩ (by decide) written attachment
    refine ⟨_,valid.append stamp fresh,?_,?_,?_⟩
    · simpa only [Placed,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using added
    · intro key' m
      rw [List.map_append] at m
      rcases List.mem_append.mp m with before|now
      · exact record_next init.1 prev leg stable (logged _ before)
      · cases List.mem_singleton.mp now
        exact .inr ⟨dest,held⟩
    · intro bad
      exact False.elim ((by decide : "轮初附身尾" ≠ "轮初附身提交") (same_pc (dest.symm.trans bad)))
  refine ⟨jobs,valid,(keep atCommit).trans written,
    fun key m => record_next init.1 prev leg stable (logged key m),?_⟩
  intro dest
  have key := fromMenu (same_pc (post.symm.trans dest))
  obtain ⟨code,area,stamp,fresh,tag,attachment⟩ := advance_host dec init
    ⟨prev,_,_,_,act,key⟩ seat rest other cycle dest
  refine ⟨code,area,stamp,?_,tag,attachment⟩
  intro used
  rcases logged _ used with m|⟨tail,_⟩
  · exact fresh m
  · exact (by decide : "轮初任意" ≠ "轮初附身尾") (key.symm.trans (same_pc (leg.pc.symm.trans tail)))


theorem accounts (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (data : PhaseSection root t v.seat e s u x pre tail middle late)
    (b : Sheet root s u v.seat e) (first : Passed root u y "轮初强制")
    (second : Passed root y w "轮初提交") (later : Remainder root w x v.seat)
    (other : q.header.m ≠ "FS") (written : w.now.lookup "attached" = some (placesOf (basePlaces size pick))) :
    ∃ jobs, Register (observed t q v) (exactScope z g d) e jobs ∧
      Placed x.now size pick (jobs.map Prod.snd) := by
  have final : Reach program x t := by
    rcases data.ending with ⟨_,_,eq⟩|⟨_,_,_,_,hop,rest,_⟩
    · rw [eq];exact .initial
    obtain ⟨_,edge⟩ := hop.real
    exact follow (.extend .initial edge) rest
  have same : e.start.post.cycle = loopN w := by
    rw [b.cycle]
    simp only [loopN,Invariant.nat,second.eq init.1 "loop" (by decide +kernel),
      first.eq init.1 "loop" (by decide +kernel),b.reset.eq init.1 "loop" (by decide +kernel)]
  let P := fun r => e.start.post.cycle = loopN r ∧
    ∀ _ : Reach program r t, Accounts (observed t q v) (exactScope z g d) e r size pick
  have holds : P x := by
    refine later.induct init.1 (intact_origin dec init) b.seat P ⟨same,?_⟩ ?_
    · intro _
      refine ⟨[],⟨by simp,by simp⟩,?_,by simp,?_⟩
      · simpa only [Placed,List.map_nil,List.append_nil] using written
      · intro eq
        exact False.elim ((by decide : "轮初尾" ≠ "轮初附身提交")
          (same_pc (later.2.1.symm.trans eq)))
    · intro r r' n l ms env guard dest k prev act leg mem post _ ih
      refine ⟨ih.1.trans (account_edges leg mem post).1.symm,?_⟩
      intro suffix
      have rest := follow (.extend .initial act.edge) suffix
      exact account_step dec init prev act leg mem post b.seat rest other ih.1 (ih.2 rest)
  obtain ⟨jobs,valid,result,_⟩ := holds.2 final
  exact ⟨jobs,valid,result⟩

end Joint.ModuleSupport.Delta.StartRound
