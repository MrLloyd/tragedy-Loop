import Protagonist.ModulePanelTime

/-! 真实原步的时间列。消息列只含同批盘差前、整差、差后三段。
    同一批中任意记录的旧盘都严格等于这批的旧侧或新侧。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Event.Evidence Rule.Space.Safety Rule.Deal.Evidence Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000

variable {j : Lean.Json} {root s u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {a : String}

def Received (s : State) (a : String) := (visible s a).foldl Panel.step {}
def AtTime (r : Row) (p : Panel) := Time r p.cycle p.day p.phase

/-- 实际 F4 制表尚需保证格项不会与行分隔符相撞。 -/
def Intact (root : State) : Prop :=
  ∀ ⦃s n l ms env mid raw old post wire⦄,
    Reach Round.program root s → normalize Round.program s = .ok (some n) → l ∈ n.labels →
    FromStep s n l ms env mid raw old post wire →
    ∀ w xs, w ≠ Rule.View.past → Display post w xs → Clean xs

theorem initial_time (init : Flow.beginGame Round.program Round.extra j = .ok root) :
    Time root.now 1 0 "开局" := by
  refine ⟨?_,?_,?_⟩
  all_goals exact initial_field init (by decide) (by decide +kernel) rfl

theorem quiet_prior {xs p i r} (silent : QuietMsgs xs) (m : r ∈ records p i xs) :
    r.prior = p := by
  obtain ⟨pre,x,tail,e,rfl⟩ := (records_iff _ _ _ _).mp m
  have h : QuietMsgs pre := by
    intro y hit
    exact silent y (by rw [e];exact List.mem_append_left _ hit)
  exact h.fold p

theorem split_prior {pre tail : List Msg} {args p i r}
    (quiet : QuietMsgs pre) (silent : QuietMsgs tail)
    (mem : r ∈ records p i (pre ++ ("盘面",args)::tail)) :
    r.prior = p ∨ r.prior = (panelRows args).foldl Panel.write p := by
  rw [records_append,quiet.fold] at mem
  rcases List.mem_append.mp mem with m|m
  · exact Or.inl (quiet_prior quiet m)
  rw [records] at m
  rcases List.mem_cons.mp m with rfl|m
  · exact Or.inl rfl
  · exact Or.inr (quiet_prior silent m)

theorem step_clock (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (h : FromStep s n l ms env mid raw old post wire)
    (seat : a ∈ who) (safe : Intact root) (p : Panel) (clock : AtTime s.now p) :
    let after := (col a ms).foldl Panel.step p
    AtTime post.now after ∧
      ∀ i r, r ∈ records p i (col a ms) → r.prior = p ∨ r.prior = after := by
  obtain ⟨x,y,k,pre,tail,first,last,keys,q1,q2,eq⟩ := displayed h init reach a
  have firstTime : Time (side post .frozen) p.cycle p.day p.phase := by
    change Time post.frozen _ _ _
    rw [h.frozen.2.2.1]
    exact clock
  obtain ⟨b,e,w,t⟩ := covers_time (current h init reach).1
  have result := panel_clock keys (timed (by decide) first firstTime)
    (timed (by decide) last t) p ⟨rfl,rfl,rfl⟩
  have updated : AtTime post.now ((changedRows x y k).foldl Panel.write p) := by
    rw [AtTime,result.1,result.2.1,result.2.2]
    exact t
  have cx := safe reach norm lab h _ _ (by decide) first
  have cy := safe reach norm lab h _ _ (by decide) last
  dsimp only
  rcases report_shape seat (plain_intact keys cx cy) with ⟨nil,none⟩|⟨args,one,batch⟩
  · rw [eq,nil,List.append_nil,List.foldl_append,q1.fold,q2.fold]
    rw [none] at updated
    refine ⟨updated,fun i r m => Or.inl (quiet_prior ?_ m)⟩
    intro x member
    exact (List.mem_append.mp member).elim (q1 x) (q2 x)
  · rw [eq,one,List.append_assoc,List.singleton_append,List.foldl_append,q1.fold,
      List.foldl_cons,q2.fold]
    have write : p.step ("盘面",args) = (changedRows x y k).foldl Panel.write p := by
      rw [← batch]; rfl
    rw [write]
    refine ⟨updated,fun _ _ m => ?_⟩
    simpa only [batch] using split_prior q1 q2 m

theorem received_time (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (blank : root.log = []) (reach : Reach Round.program root s)
    (seat : a ∈ who) (safe : Intact root) : AtTime s.now (Received s a) := by
  induction reach with
  | initial =>
    have empty : visible root a = [] := by simp [visible,blank]
    rw [Received,empty,List.foldl_nil]
    exact initial_time init
  | extend path last ih =>
    obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp last
    obtain ⟨_,sent,_⟩ := EffectSupport.delta ran
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init path norm lab sent
    have next := (step_clock init path norm lab h seat safe _ ih).1
    rw [h.recorded ran,Received,visible_record,List.foldl_append]
    exact next

end Joint.ModuleSupport.Delta
