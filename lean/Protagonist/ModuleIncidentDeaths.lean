import Protagonist.ModuleIncidentTrigger

/-! 从死时、提交、尾和布道者多次移动逐原步逆查本段内致死提交，排除空袋和纯主人公请求。 -/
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

def group := (List.range Event.stageCount).flatMap fun i =>
  let k := Event.address "七死时" i
  [k,k ++ "提交",k ++ "尾",k ++ "再"]

def inward (n : Node) (gate : E) : Rule.Space.Cost.Target → Bool
  | .jump k => !group.contains k || group.contains n.key ||
      (n.point == 311 && sameE gate (expr "G4.死时触发"))
  | _ => true

theorem trigger_points : program.nodes.all fun n =>
    (!(n.point == 312 || n.point == 313) || group.contains n.key) &&
    n.effect.exits.all (fun e => inward n e.1 (target e.2)) := by decide +kernel

def Activated (s : State) : Prop :=
  ∃ ys out, eval program.library (Source.view (snapshot s)) [("_单位",.b true)]
      (expr "G3.冻结死亡") = .ok (.pair ys out) ∧ ys ≠ .many .set cardT []

theorem Activated.real (h : Activated s) {bag : V}
    (given : s.now.lookup "deathRequests" = some bag) (empty : Track.NoPerson bag) : False := by
  obtain ⟨_,_,hit,yes⟩ := h
  obtain ⟨_,eq⟩ := Track.unhurt_given empty
    ((visible_lookup (t:=Death.bagTy) (by rfl) _).trans given) hit
  exact yes (V.pair.inj eq).1

theorem Activated.nonempty (h : Activated s) : s.now.lookup "deathRequests" ≠ some Track.noRequests :=
  fun eq => h.real eq ⟨[],rfl,by intro x; rfl⟩

theorem back {v : State} {n' : Normal} {l' : Label} {ms' : List Message} {k}
    (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root v) (before : ActualStep v s n' l' ms')
    (pc : s.pc = pcAt k) (death : k ∈ group) :
    n'.node.key ∈ group ∨ n'.node.point = 311 ∧ Activated v := by
  obtain ⟨_,gate,dest,tr⟩ := before.transit init reach
  have ok := List.all_eq_true.mp trigger_points _ tr.mem
  have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (gate,dest) tr.entry
  rw [tr.jump pc,inward,List.contains_iff_mem.mpr death,Bool.not_true,Bool.false_or] at edge
  rcases Bool.or_eq_true_iff.mp edge with hit|arrive
  · exact .inl (List.contains_iff_mem.mp hit)
  obtain ⟨point,shape⟩ := Bool.and_eq_true_iff.mp arrive
  change sameE gate _ = true at shape
  have good := tr.guard
  rw [Progress.view,Source.actual_view tr.mem,sameE_eq shape] at good
  exact .inr ⟨beq_iff_eq.mp point,alert good⟩

theorem locate_trigger {k}
    (init : Flow.beginGame program extra j = .ok root)
    (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (path : Trace a u t middle) (same : Unchanged middle) (pc : t.pc = pcAt k) (death : k ∈ group) :
    ∃ y w prev lbl ns, Reach program root y ∧ ActualStep y w prev lbl ns ∧
      prev.node.point = 311 ∧ From301 d root a e y ∧ Activated y ∧ Reach program w t := by
  induction path generalizing k with
  | nil =>
    rcases back init h.pre (n':=n) (l':=l) (ms':=ms) ⟨h.norm,h.legal,h.edge,h.sent⟩ pc death
      with mem|⟨pt,_⟩
    · rw [h.inputs.1] at mem
      exact False.elim ((by decide +kernel : "七事件" ∉ group) mem)
    rw [h.point] at pt; contradiction
  | @next x y xs ys path hop ih =>
    obtain ⟨n',l',ms',norm,lab,ran,sent,_⟩ := hop.ran
    have act : ActualStep x y n' l' ms' := ⟨norm,lab,ran,sent⟩
    have reach := path.after (fresh h init).prev
    have early : Unchanged xs := fun _ m => same _ (List.mem_append_left _ m)
    rcases back init reach act pc death with mem|⟨pt,started⟩
    · obtain ⟨r,b,n,l,ms,pre,act',valid,source,occur,more⟩ :=
        ih early (pc_key init reach norm) mem
      exact ⟨r,b,n,l,ms,pre,act',valid,source,occur,.extend more act.edge⟩
    exact ⟨x,y,n',l',ms',reach,act,pt,⟨_,_,_,_,_,_,_,_,_,_,_,_,h,path,early⟩,started,.initial⟩

theorem Frame.before312 (f : Frame d root a e s n)
    (init : Start q (d.json z g) root) (_dec : Decoded z g cap i d)
    (act : ActualStep s u n l ms) (pt : n.node.point = 312 ∨ n.node.point = 313) :
    ∃ y w prev lbl ns, Reach program root y ∧ ActualStep y w prev lbl ns ∧
      prev.node.point = 311 ∧ From301 d root a e y ∧ Activated y ∧ Reach program w s := by
  rcases f with wrong|⟨_,_,_,_,_,_,_,_,_,_,_,_,h,path,same⟩
  · rw [wrong] at pt;simp at pt
  have reach := path.after (fresh h init.1).prev
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 reach
  have head := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp trigger_points _ tr.mem)).1
  have valid : (n.node.point == 312 || n.node.point == 313) = true := by simpa using pt
  rw [valid,Bool.not_true,Bool.false_or] at head
  exact locate_trigger init.1 h path same tr.pc (List.contains_iff_mem.mp head)

end Joint.ModuleSupport.Origin.Incident
