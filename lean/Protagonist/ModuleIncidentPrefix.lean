import Protagonist.ModuleIncidentDeaths

/-! 到达七段处理前没有经过七愚者、事件尾、下一阶段或下一日。 -/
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

def closedKeys := ["七完成后","七愚者","七愚者尾","七现象","七步尾","事件步尾",
    "事件尾","事件尾提交","事件尾完成","进入交替"]

def InStages (k : String) := k ∈ seventh ∧ k ∉ closedKeys

def active (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => !seventh.contains k || closedKeys.contains k ||
      (!closedKeys.contains n.key && [302,310,311,312,313,314].contains n.point)
  | _ => true

theorem handled : program.nodes.all fun n =>
    !seventh.contains n.key || n.key == "七事件" ||
    n.effect.exits.all fun x => active n (target x.2) := by decide +kernel

theorem still_active {k} (h : Within root s)
    (init : Flow.beginGame program extra j = .ok root)
    (act : ActualStep s u n l ms) (pc : u.pc = pcAt k) (early : InStages k) :
    InStages n.node.key ∧ n.node.point ∈ [302,310,311,312,313,314] := by
  obtain ⟨mem,late,_⟩ := h.step init act
  obtain ⟨_,_,_,tr⟩ := act.transit init h.prev
  have ok := List.all_eq_true.mp handled _ tr.mem
  rw [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,
    beq_eq_false_iff_ne.mpr late,Bool.false_or] at ok
  have yes := List.all_eq_true.mp ok _ tr.entry
  rw [tr.jump pc,active,List.contains_iff_mem.mpr early.1,Bool.not_true,Bool.false_or,
    show closedKeys.contains k = false by simp [early.2],Bool.false_or] at yes
  exact ⟨⟨mem,by simpa using (Bool.and_eq_true_iff.mp yes).1⟩,
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).2⟩

theorem From301.before_core {k} {P : State → Prop} (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (pc : x.pc = pcAt k) (sel : InStages k)
    (begin : ∀ {s u n l ms env mid raw old post wire},
      Announcement d root u a e s u n l ms env mid raw old post wire → P u)
    (step : ∀ {s u n l ms}, From301 d root a e s → Reach program root s →
      ActualStep s u n l ms → n.node.point ∈ [302,310,311,312,313,314] →
      InStages n.node.key → (∃ k, u.pc = pcAt k ∧ InStages k) → P s → P u) :
    P x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,path,same⟩ := f
  induction path generalizing k with
  | nil => exact begin head
  | @next s u xs ys path hop ih =>
    have kept : Unchanged xs := fun _ m => same _ (List.mem_append_left _ m)
    have h := (fresh head init.1).last init.1 (intact_origin dec init) head.seat path kept
    obtain ⟨n,l,ms,norm,lab,ran,sent,_⟩ := hop.ran
    have act : ActualStep s u n l ms := ⟨norm,lab,ran,sent⟩
    obtain ⟨still,pts⟩ := still_active h init.1 act pc sel
    exact step ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,path,kept⟩ h.prev act pts still ⟨k,pc,sel⟩
      (ih (pc_key init.1 h.prev norm) still kept)

theorem From301.before {k} {P : State → Prop} (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (pc : x.pc = pcAt k) (sel : k ∈ Track.selections)
    (begin : ∀ {s u n l ms env mid raw old post wire},
      Announcement d root u a e s u n l ms env mid raw old post wire → P u)
    (step : ∀ {s u n l ms}, From301 d root a e s → Reach program root s →
      ActualStep s u n l ms → n.node.point ∈ [302,310,311,312,313,314] →
      InStages n.node.key → (∃ k, u.pc = pcAt k ∧ InStages k) → P s → P u) :
    P x := by
  have checked : Track.selections.all (fun k => seventh.contains k && !closedKeys.contains k) :=
    by decide +kernel
  have good := List.all_eq_true.mp checked k sel
  exact f.before_core init dec pc (by simpa [InStages] using good) begin step

end Joint.ModuleSupport.Origin.Incident
