import Protagonist.ModuleUseDenySide
import Protagonist.ModuleEventClaim

/-! 每一条揭示回到实际原消息与实际取值。死时、亲友、友好发动、忍者、轮末改名和事件均在列。 -/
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

theorem full_disclosure (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (loaded : ∃ p, Make.loadSlots seed.m p = .ok g.p) (seat : v.seat ∈ who)
    (nonFS : q.header.m ≠ "FS") (use : ActualRead root t v.seat u)
    (kind : u.kind = "揭示") : PairOK (observed t q v) seed g d u := by
  have rel : Action.relevant u.msg = true := by rw [Action.relevant,← Read.kind,kind];rfl
  obtain ⟨s,after,n,l,ms,env,mid,raw,old,post,wire,m,read⟩ := locate_read init use rel
  have pos := read.pos
  rw [kind] at pos
  have valid : n.node.point ∈ KeyDeath.points ∨ n.node.point = 80 ∨
      n.node.point = 203 ∨ n.node.point = 207 ∨ n.node.point = 218 ∨ n.node.point = 311 := by
    have group : ∀ i ∈ [109,503,510,80,312,203,207,216,218,222,311],
        i ∈ KeyDeath.points ∨ i = 80 ∨ i = 203 ∨ i = 207 ∨ i = 218 ∨ i = 311 := by decide
    exact group _ (List.contains_iff_mem.mp pos)
  rcases valid with h|h|h|h|h|h
  · exact death dec init read loaded kind h
  · exact friend dec init seat read kind nonFS h
  · exact claimed dec init seat read kind nonFS h
  · exact ninja_message dec init seat read kind nonFS h
  · exact completed dec init seat read kind nonFS h
  · exact Origin.Track.confession_message dec init seat read kind nonFS h

theorem active_notice (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root t) (nonFS : q.header.m ≠ "FS")
    (mem : u ∈ (observed t q v).notifications) : ActualRead root t v.seat u := by
  simp only [observed,beq_iff_eq,nonFS,if_false,extract,List.mem_filter] at mem
  exact (active_reads (start_log init) reach _ _).mp mem.1

theorem key_pair (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (loaded : ∃ p, Make.loadSlots seed.m p = .ok g.p) (seat : v.seat ∈ who)
    (reach : Reach Round.program root t) (nonFS : q.header.m ≠ "FS") :
    ∀ r ∈ (observed t q v).notifications, isKey r → ∃ a, r.msg = ("揭示",[a,"密钥"]) := by
  rintro r mem ⟨kind,h⟩
  obtain ⟨a,k,msg⟩ := (full_disclosure dec init loaded seat nonFS
    (active_notice init reach nonFS mem) kind).1
  rw [msg] at h
  exact ⟨a,msg.trans (by rw [show k = "密钥" from Option.some.inj h])⟩


end Joint.ModuleSupport.Notice.Use
