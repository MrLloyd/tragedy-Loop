import Protagonist.ModuleEventFailurePath

/-! 301 公告后的同批后缀、全部完整整步、以及首次换相之前的出口
    前缀分开处理。只有确实见到出口才能排除尚未提交的死时来源。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace EventFailure
open Prior Origin.Incident
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {note key actor : String} {middle late : List Read}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


theorem initial (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (head : Announcement d root u a e s u n l ms env mid raw old post wire)
    (rows : pre ++ e.start :: tail = slice s a ms) :
    Report (exactScope r g d) u tail := by
  have act : ActualStep s u n l ms := ⟨head.norm,head.legal,head.edge,head.sent⟩
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 head.pre
  have blank : sentFailure tail → False := by
    rintro ⟨b,inside,kind⟩
    have quiet : passive n.node = true := by rw [passive,head.point]; rfl
    exact no_failure init.1 head.pre head.step quiet (a:=a) ⟨b,by rw [← rows];simp [inside],kind⟩
  have pt : n.node.point ∈ points := by rw [head.point];decide
  have noWait : ¬pending u := by
    intro yes
    rcases (at_wait tr pt).1 yes with active|⟨⟨_,k,mem,pc⟩,_⟩
    · rw [head.point] at active; contradiction
    · rw [same_pc (pc.symm.trans tr.pc),head.inputs.1] at mem
      exact (by decide : "七事件" ∉ touched) mem
  refine ⟨fun h => False.elim (blank h),fun h => False.elim (noWait h),
    fun _ _ => ⟨began init.1 head,?_⟩⟩
  rintro ⟨b,m,hit⟩
  have dead := (at_point tr.mem pt).2.2.1
  rw [head.point] at dead
  have stable := dead.resolve_left (by decide)
  exact False.elim (no_loss dec init head.pre act head.seat (.inr stable)
    ⟨b,by rw [← rows];simp [m],hit⟩)

theorem sequence (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (head : Announcement d root u a e s u n l ms env mid raw old post wire)
    (rows : pre ++ e.start :: tail = slice s a ms)
    (walk : Trace a u x middle) (ok : Unchanged middle)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    Report (exactScope r g d) x (tail ++ middle) := by
  induction walk with
  | nil =>
    rw [List.append_nil]
    exact initial dec init head rows
  | @next y z first last path hop ih =>
    rw [←List.append_assoc]
    have clear : Unchanged first := fun _ m => ok _ (List.mem_append_left _ m)
    have prev := path.after (Incident.fresh head init.1).prev
    obtain ⟨n,l,ms,norm,lab,exec,sent,rfl⟩ := hop.ran
    have act : ActualStep y z n l ms := ⟨norm,lab,exec,sent⟩
    have frame : Frame d root a e y n := .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,path,clear⟩
    exact Report.advance dec init prev head.seat act frame line (ih clear)

theorem exit (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (path : From301 d root a e x) (seat : a ∈ who)
    (ending : Ending a t x late e.exit) :
    ¬sentFailure late ∧ ¬killed (exactScope r g d) late ∧
      (e.exit.isSome = true → ¬pending x) := by
  rcases ending with ⟨eq,rfl,_⟩|⟨out,y,rest,_,hop,_,_,changed,_⟩
  · simp [sentFailure,killed,eq]
  have safe := intact_origin dec init
  have now := path.within init.1 safe
  have different := hop.distinct init.1 now.prev safe (r:=out) (by simp) changed
  obtain ⟨n,l,ms,norm,lab,exec,sent,rows⟩ := hop.ran
  have act : ActualStep x y n l ms := ⟨norm,lab,exec,sent⟩
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 now.prev
  have inPhase := (now.step init.1 act).2.2.1
  obtain ⟨outside,_,_,dead,silent⟩ := (at_point tr.mem inPhase).2.2.2.2.2.2.resolve_left
    (fun stable => different (tr.unchanged stable))
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 now.prev norm lab sent
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,m,kind⟩
    exact no_failure init.1 now.prev h silent (a:=a)
      ⟨b,by rw [← rows];exact List.mem_append_left _ m,kind⟩
  · rintro ⟨b,m,hit⟩
    exact no_loss dec init now.prev act seat (.inr dead)
      ⟨b,by rw [← rows];exact List.mem_append_left _ m,hit⟩
  · rintro _ ⟨_,_,mem,pc⟩
    exact outside (same_pc (pc.symm.trans tr.pc) ▸ mem)

theorem complete (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q vis).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    FailureOK (exactScope r g d) e := by
  obtain ⟨s,u,x,pre,tail,middle,late,n,l,ms,env,mid,raw,old,post,wire,h,head,rows,_⟩ :=
    event_section init dec reach mem
  have ok : Unchanged middle := fun y m =>
    h.stable _ (by rw [h.body];exact List.mem_append_left _ (List.mem_append_right _ m))
  have ready := sequence dec init head rows h.walk ok line
  obtain ⟨silent,safe,left⟩ := exit dec init
    (e:=e) ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,h.walk,ok⟩ h.seat h.ending
  have seen (k : String) : e.has k = true ↔ ∃ b ∈ e.body, b.kind = k := by
    simp only [Section.has,List.any_eq_true,beq_iff_eq]
  have report : e.has "失败" = true ↔ sentFailure (tail ++ middle) := by
    have eq : e.has "失败" = true ↔ sentFailure e.body := seen _
    rw [h.body,failure_append,or_iff_left silent] at eq
    exact eq
  have causes : Selected (deaths (exactScope r g d) e) ↔ killed (exactScope r g d) (tail ++ middle) :=
    selected.trans (by rw [h.body,killed_append,or_iff_left safe])
  unfold FailureOK
  split
  next yes => exact causes.mpr (ready.seen (report.mp yes))
  next no =>
    split
    next cond =>
      obtain ⟨done,off⟩ := Bool.and_eq_true_iff.mp cond
      have clear : ¬hero (tail ++ middle) := by
        intro hit
        have mark : hero e.body := by rw [h.body,hero_append];exact .inl hit
        rw [(seen _).mpr mark] at off
        contradiction
      exact fun m => left done ((ready.absent (mt report.mpr no) clear).2 (causes.mp m))
    next => trivial

end EventFailure

end Joint.ModuleSupport.Delta
