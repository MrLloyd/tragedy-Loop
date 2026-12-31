import Protagonist.ModuleEventConfession

/-! 每个 311 的直接前驱是同一位置的 310。这里以正式控制弧定位，
    连续两个阶段间没有夹入其他规则或借用上一批的 eventBatch。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

open Delta.KeyImpact

variable {p : Actor} {part : V}

variable {gate : E} {dest : Exit} {j : Nat} {a : String}

def commits := (List.range stageCount).map (Event.address "七提交")
def selections := (List.range stageCount).map (Event.address "七段")

def beforeSubmit (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump dest => !commits.contains dest || selections.contains n.key
  | _ => true

def connected (n : Node) := (n.point != 311 || commits.contains n.key) &&
    n.effect.exits.all (fun pair => beforeSubmit n (target pair.2))

theorem connected_cases : Round.program.nodes.all connected = true := by decide +kernel

structure Before (root s t : State) (n : Normal) (l : Label) (env : Row) (gate : E)
    (dest : Exit) : Prop where
  prev : Reach Round.program root s
  actual : Transit s t l n env gate dest
  chosen : n.node.key ∈ selections

theorem previous {j : Lean.Json} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t)
    (pc : t.pc = pcAt n.node.key) (mem : n.node ∈ Round.program.nodes)
    (pt : n.node.point = 311) :
    ∃ s prev l env gate dest, Before root s t prev l env gate dest := by
  have head := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp connected_cases _ mem)).1
  simp only [pt,bne_self_eq_false,Bool.false_or] at head
  cases reach with
  | initial =>
    rw [← same_pc ((Finale.initial_control init).2.symm.trans pc)] at head
    contradiction
  | @extend s t l reach edge =>
    obtain ⟨m,env,gate,dest,jump⟩ := transit Invariant.installed_verify init reach edge
    have ok := List.all_eq_true.mp connected_cases _ jump.mem
    have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (gate,dest) jump.entry
    rw [jump.jump pc,beforeSubmit,head,Bool.not_true,Bool.false_or] at valid
    exact ⟨_,_,_,_,_,_,reach,jump,List.contains_iff_mem.mp valid⟩

theorem Before.key (h : Before root s t n l env gate dest) :
    ∃ j, j < stageCount ∧ n.node.key = Event.address "七段" j := by
  obtain ⟨j,mem,eq⟩ := List.mem_map.mp h.chosen
  exact ⟨j,List.mem_range.mp mem,eq.symm⟩

theorem Before.board (h : Before root s t n l env gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) :
    Board r g d s.now (Delta.Received s a) (Source.view (snapshot s)) := by
  have pos := h.chosen
  have checks : selections.all (fun k => !beforeReset.contains k && !Plot.awaySites.contains k) :=
    by decide +kernel
  have yes := List.all_eq_true.mp checks _ pos
  simp at yes
  refine board_at dec init h.prev h.actual.pc yes.1 yes.2 seat ?_
  have allowed : boardKeys.all (fun k => (grant Round.program.schema 310 .now k).isSome) := by decide +kernel
  intro k inside
  obtain ⟨ty,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allowed _ inside)
  exact window read

theorem unpack {x : V} (type : Typed x Event.impactT)
    (see : InPath (fun u => Has (exposure p) u) revealSlot x) : uncover x p := by
  obtain ⟨a,b,rfl,_,next⟩ := typed_pair type
  obtain ⟨c,d,rfl,_,next⟩ := typed_pair next
  obtain ⟨e,f,rfl,_,next⟩ := typed_pair next
  obtain ⟨g,i,rfl,_,next⟩ := typed_pair next
  obtain ⟨j,k,rfl,_,_⟩ := typed_pair next
  exact ⟨_,_,_,_,_,_,rfl,see _ _ rfl _ _ rfl _ _ rfl _ _ rfl _ _ rfl⟩

theorem Before.confessed (h : Before root s t n l env gate dest)
    (init : Start q (d.json r g) root) (scope : Stored P s.now) (none : P "")
    (froze : Delta.KeyImpact.Frozen t p) :
    ∃ k, P k ∧ Confessor k ∧ ∃ i result meta x,
      i < (Invariant.items (Source.view (snapshot s)).now "eventTracks").length ∧
      eval confessionLib (Source.view (snapshot s)) (args i) Event.confess = .ok result ∧
      Has (.pair meta x) result ∧ uncover x p := by
  obtain ⟨j,hi,key⟩ := h.key
  obtain ⟨v,read,path⟩ := selected h.actual.run h.actual.mem key hi scope none
    (silent P _) (accepts P _) (isolated P _)
  have full := (Invariant.reachable_layout init.1 (.extend h.prev h.actual.raw)).1
  obtain ⟨_,look,ty⟩ := full.1 "eventBatch" _ rfl
  change t.now.lookup "eventBatch" = _ at look
  rw [read] at look; cases look
  obtain ⟨ys,rfl,typed⟩ := typed_many ty
  obtain ⟨x,mem,seen⟩ := froze
  rw [Invariant.items,read] at mem
  have what := unpack (typed x mem) seen
  obtain ⟨k,valid,kind,i,result,meta,idx,ran,used⟩ := path x ⟨_,_,_,rfl,mem⟩ p what
  exact ⟨k,valid,kind,i,result,meta,x,idx,ran,used,what⟩

theorem confessor_scope (allowed : Local m k) (kind : Confessor k) :
    (m = "MZ" ∧ k = "MZ.E9") ∨ (m = "LL" ∧ k = "LL.E8") := by
  have check : incidentRows.all (fun row =>
      ((row.2.1 != "MZ.E9") || row.1 == "MZ") &&
      ((row.2.1 != "LL.E8") || row.1 == "LL")) := by decide +kernel
  rcases allowed with rfl|inside
  · rcases kind with h|h <;> contradiction
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp inside
  obtain ⟨mem,eq⟩ := List.mem_filter.mp member
  have ok := List.all_eq_true.mp check _ mem
  rw [←beq_iff_eq.mp eq]
  rcases kind with k|k
  · exact .inl ⟨by simpa [k] using (Bool.and_eq_true_iff.mp ok).1,k⟩
  · exact .inr ⟨by simpa [k] using (Bool.and_eq_true_iff.mp ok).2,k⟩

theorem source311 (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root t)
    (pc : t.pc = pcAt n.node.key) (h : FromStep t n l ms env mid raw old post wire)
    (pt : n.node.point = 311) {msg : Message} (mem : msg ∈ old) (kind : msg.kind = "揭示") :
    ∃ p s prev l env gate dest, msg = notice p ∧ Before root s t prev l env gate dest ∧
      (r.m = "MZ" ∨ r.m = "LL") ∧ ∃ i result meta x,
        i < (Invariant.items (Source.view (snapshot s)).now "eventTracks").length ∧
        eval confessionLib (Source.view (snapshot s)) (args i) Event.confess = .ok result ∧
        Has (.pair meta x) result ∧ uncover x p := by
  obtain ⟨p,frozen,eq⟩ := frozen_notice init.1 reach h
    (Invariant.reachable_layout init.1 reach).1 pt mem kind
  obtain ⟨s,prev,l,env,gate,dest,before⟩ := previous init.1 reach pc h.node pt
  obtain ⟨k,allowed,key,evidence⟩ := before.confessed init (tracks_at init dec before.prev) (.inl rfl) frozen
  exact ⟨_,_,_,_,_,_,_,eq,before,(confessor_scope allowed key).imp And.left And.left,evidence⟩

end Joint.ModuleSupport.Origin.Track
