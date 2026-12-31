import Protagonist.PlotInitial

/-! 对任何正式步，增密提取器按投影后的原编号消费同一批。无盘差与无关消息都不改旧侧。 -/
namespace Joint.Plot
open Rule Rule.Machine Rule.Deal Rule.Ledger Rule.Space.Safety
  Joint.ModuleSupport.Delta Joint.ModuleSupport.Origin
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def archive (s : State) (a : String) : Scan := (visible s a).zipIdx.foldl Scan.push {}

def offered (i : Nat) (prev next : Public) (z : String) : Option Gain :=
  if prev.amount z < next.amount z then some (Gain.mk i prev z (next.amount z)) else none

def batch (i : Nat) (prev next : Public) : List Gain :=
  if prev.phase == "5" then Make.boards.filterMap (offered i prev next) else []

theorem batch_none (i s) : batch i s s = [] := by
  unfold batch
  split
  · exact List.filterMap_eq_nil_iff.mpr (fun _ _ => if_neg (Nat.lt_irrefl _))
  · rfl

theorem archive_skip {xs} (q : QuietMsgs xs) (i : Nat) (s : Scan) :
    (xs.zipIdx i).foldl Scan.push s = s := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have ignore : s.push (x,i) = s := by
      simp only [Scan.push,bne_iff_ne,q x (List.mem_cons_self ..),ne_eq,not_false_eq_true,if_true]
    rw [List.zipIdx_cons,List.foldl_cons,ignore]
    exact ih (fun y m => q y (List.mem_cons_of_mem _ m)) _

theorem step_scan (s : Scan) (args : List String) (i : Nat) :
    let out := (panelRows args).foldl Public.write s.publicState
    s.push (("盘面",args),i) = ⟨out,(batch i s.publicState out).reverse ++ s.rev⟩ := by rfl

variable {j : Lean.Json} {first s t : State} {l : Label} {a : String} {p : Choice}

theorem Aligned.after (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s) (edge : Rule.Machine.step Round.program s l = .ok t)
    (safe : Intact first) (seat : a ∈ who)
    (prev : Aligned p s.now (archive s a).publicState) :
    Aligned p t.now (archive t a).publicState ∧
      ∃ i, extract (visible t a) = extract (visible s a) ++
        batch i (archive s a).publicState (archive t a).publicState := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨x,y,k,pre,tail,old,new,keys,q1,q2,eq⟩ := displayed h init reach a
  have next : post.now = t.now := (congrArg State.now (h.recorded ran)).symm
  have moved : visible t a = visible s a ++ col a ms := by
    rw [h.recorded ran,visible_record];rfl
  have left := grid_actual init reach (by decide) old h.frozen.2.2.1
  have right := grid_actual init (Reach.extend reach edge) (by decide) new next
  have updated := prev.step left right keys (reachable_stock init reach)
    (Invariant.reachable_layout init (Reach.extend reach edge)).1.1
  have cx := safe reach norm lab h _ _ (by decide) old
  have cy := safe reach norm lab h _ _ (by decide) new
  simp only [archive,extract,moved,List.zipIdx_append,List.foldl_append]
  rcases report_shape seat (plain_intact keys cx cy) with ⟨nil,none⟩|⟨args,one,rows⟩
  · rw [eq,nil,List.append_nil,List.zipIdx_append,List.foldl_append,archive_skip q1,archive_skip q2]
    rw [none] at updated
    exact ⟨updated,0,by rw [batch_none,List.append_nil]⟩
  · rw [eq,one,List.append_assoc,List.singleton_append,List.zipIdx_append,List.foldl_append,
      archive_skip q1,List.zipIdx_cons,List.foldl_cons,archive_skip q2,step_scan]
    simp only [rows,List.reverse_append,List.reverse_reverse]
    exact ⟨updated,_,rfl⟩

theorem Aligned.reachable (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (safe : Intact first) (seat : a ∈ who) (land : FirstLand p first)
    (reach : Reach Round.program first s) : Aligned p s.now (archive s a).publicState := by
  induction reach with
  | initial =>
    have empty : visible first a = [] := by simp [visible,(Finale.initial_control init).1]
    rw [archive,empty]
    exact Aligned.initial init land
  | extend prev last ih => exact (ih.after init prev last safe seat).1

end Joint.Plot
