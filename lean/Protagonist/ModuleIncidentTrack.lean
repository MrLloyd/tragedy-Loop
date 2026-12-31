import Protagonist.ModuleIncidentBody
import Protagonist.ModuleEventBefore
import Protagonist.ModuleEventWidth

/-! 311 直接前驱在同一 301 后。冻结动作取自本段实际走过的最后一个 310，保留 301 的原位及整个前缀。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}


theorem last310 {v : State} {n' : Normal} {l' : Label} {ms' : List Message}
    (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root v) (before : ActualStep v s n' l' ms')
    (act : ActualStep s u n l ms) (pt : n.node.point = 311) :
    ∃ env gate dest, Track.Before root v s n' l' env gate dest := by
  obtain ⟨_,_,_,h⟩ := act.transit init (.extend reach before.edge)
  have head := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp Track.connected_cases _ h.mem)).1
  simp only [pt,bne_self_eq_false,Bool.false_or] at head
  obtain ⟨env,gate,dest,tr⟩ := before.transit init reach
  have ok := List.all_eq_true.mp Track.connected_cases _ tr.mem
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (gate,dest) tr.entry
  rw [tr.jump h.pc,Track.beforeSubmit,head,Bool.not_true,Bool.false_or] at valid
  exact ⟨_,_,_,reach,tr,List.contains_iff_mem.mp valid⟩

theorem Frame.before311 (f : Frame d root a e s n)
    (init : Start q (d.json z g) root) (_dec : Decoded z g cap i d)
    (act : ActualStep s u n l ms) (pt : n.node.point = 311) :
    ∃ w prev l env gate dest, Track.Before root w s prev l env gate dest ∧ From301 d root a e w := by
  rcases f with wrong | ⟨v,w,start,label,rows,env,mid,raw,old,post,wire,prefixRows,h,path,same⟩
  · rw [wrong] at pt;contradiction
  cases path with
  | nil =>
    obtain ⟨_,_,_,prior⟩ := last310 init.1 h.pre
      (n':=start) (l':=label) (ms':=rows) ⟨h.norm,h.legal,h.edge,h.sent⟩ act pt
    have bad := prior.chosen
    rw [h.inputs.1] at bad
    exact False.elim ((by decide +kernel : "七事件" ∉ Track.selections) bad)
  | next path hop =>
    obtain ⟨n',l',ms',norm,lab,ran,sent,_⟩ := hop.ran
    have reach := path.after (fresh h init.1).prev
    obtain ⟨_,_,_,prior⟩ := last310 init.1 reach
      (n':=n') (l':=l') (ms':=ms') ⟨norm,lab,ran,sent⟩ act pt
    exact ⟨_,_,_,_,_,_,prior,_,_,_,_,_,_,_,_,_,_,_,_,h,path,fun _ m => same _ (List.mem_append_left _ m)⟩

def frozen := ["eventKey","eventActors","actorZone","loop","day","called","eventReal","calendar"]

structure Carry (u x : State) : Prop where
  same : ∀ k ∈ frozen, x.now.lookup k = u.now.lookup k
  tracks : ∀ {P : String → Prop}, Track.Closed P → Track.Stored P u.now →
    Track.Stored P x.now ∧ Track.Width x.now = Track.Width u.now

theorem kept : program.nodes.all fun n =>
    !seventh.contains n.key || n.key == "七事件" ||
    (frozen.all (stableField n) &&
      (stableField n "eventTracks" ||
        (List.range Rule.Event.stageCount).any fun i => n.key == Event.address "七段" i)) := by
  decide +kernel

theorem Within.carry (h : Within root s) (init : Flow.beginGame program extra j = .ok root)
    (act : ActualStep s u n l ms) : Carry s u := by
  obtain ⟨_,_,_,tr⟩ := act.transit init h.prev
  obtain ⟨mem,late,_⟩ := h.step init act
  have ok := List.all_eq_true.mp kept _ tr.mem
  rw [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,beq_eq_false_iff_ne.mpr late,
    Bool.false_or] at ok
  obtain ⟨static,dynamic⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun k hk => tr.unchanged (List.all_eq_true.mp static k hk),?_⟩
  intro P closed old
  rcases Bool.or_eq_true_iff.mp dynamic with no|step
  · have eq := tr.unchanged no
    simpa only [Track.Stored,Track.Width,Invariant.items,eq,and_true] using old
  obtain ⟨i,lt,tag⟩ := List.any_eq_true.mp step
  exact ⟨Track.advance closed old act.ran tr.mem (beq_iff_eq.mp tag) (List.mem_range.mp lt),
    Track.step_width old act.ran tr.mem (beq_iff_eq.mp tag) (List.mem_range.mp lt)⟩

theorem carry_walk (h : Within root u) (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who)
    (path : Trace a u x middle) (same : Unchanged middle) : Carry u x := by
  induction path with
  | nil => exact ⟨fun _ _ => rfl,fun _ initial => ⟨initial,rfl⟩⟩
  | @next s t xs ys path hop ih =>
    have prev : Unchanged xs := fun _ m => same _ (List.mem_append_left _ m)
    have before := ih prev
    obtain ⟨n,l,ms,norm,lab,ran,sent,_⟩ := hop.ran
    have step := (h.last init safe seat path prev).carry init
      (n:=n) (l:=l) (ms:=ms) (u:=t) ⟨norm,lab,ran,sent⟩
    refine ⟨fun k m => (step.same k m).trans (before.same k m),?_⟩
    intro P closed old
    obtain ⟨one,width⟩ := before.tracks closed old
    obtain ⟨two,eq⟩ := step.tracks closed one
    exact ⟨two,eq.trans width⟩

theorem From301.source (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d) :
    ∃ s u n l ms env mid raw old post wire,
      Announcement d root u a e s u n l ms env mid raw old post wire ∧
      Reach program u x ∧ Carry u x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,path,ok⟩ := f
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,head,path.reach,
    carry_walk (fresh head init.1) init.1 (intact_origin dec init) head.seat path ok⟩

end Joint.ModuleSupport.Origin.Incident
