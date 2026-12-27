import Rules.ProgressCursor
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine
open Friendly.Evidence.Phase (starts starts_yes ends ends_yes win stay tailValue onEnd)

def zones : List (String × List String) :=
  [("5",["五任意","五步尾","五尾","五提交","五强制"]),
  ("6",["六友好","六步尾","六尾","六提交","六强制"]),
  ("9",["九任意","九步尾","九完成后","九强制完成","九强制死时再","九强制死时尾","九强制死时提交","九强制死时","九强制提交","九参数","九前步尾","九取下","九附身续","九附身尾","九附身死时再","九附身死时尾","九附身死时提交","九附身死时","九附身提交","九强制","九日槽尾","九日槽"])]

def Anchored (s : State) :=
  ∀ p ks, (p,ks) ∈ zones → ∀ k ∈ ks, s.pc = pcAt k →
    s.now.lookup "phase" = some (.key "文本" p)

def inPlace (n : Node) (g : E) :=
  stableField n "phase" ||
  (columns n && starts stay g && Agree.containsWrite n.effect.patch "phase" tailValue)

def anchor (n : Node) (g : E) (k p : String) (keys : List String) : Bool :=
  !keys.contains k ||
  (n.effect.patch.any fun w => w.1 == "phase" && sameE w.2 (txt p)) ||
  (p == "6" && starts Round.isEnd g && columns n &&
    Agree.containsWrite n.effect.patch "phase" (onEnd "6")) ||
  (inPlace n g && (keys.contains n.key || ends ((f "phase").eq (txt p)) g))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem anchor_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => match target e.2 with
      | .jump k => zones.all (fun z => anchor n e.1 k z.1 z.2)
      | _ => true)) = true := by decide +kernel

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.tail_keep (e : Transit s t l n env g out)
    (safe : inPlace n.node g = true) :
    t.now.lookup "phase" = s.now.lookup "phase" := by
  rcases Bool.or_eq_true_iff.mp safe with keep|tail
  · exact e.unchanged keep
  obtain ⟨head,w⟩ := Bool.and_eq_true_iff.mp tail
  obtain ⟨pre,first⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨mid,_,value,actual,agree,_⟩ := commit_observation e.run e.bound pre (Agree.containsWrite_mem w)
  obtain ⟨emptyWin,noDemand⟩ := checked_both (starts_yes first e.guard)
  have sameWin : eval Round.program.library mid (env ++ n.env) win =
      eval Round.program.library (view n.node.point s) (env ++ n.env) win :=
    frame_read _ agree
  have winner : eval Round.program.library mid (env ++ n.env) (empty win) = .ok (.b true) := by
    simp only [empty,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,sameWin] at emptyWin ⊢
    exact emptyWin
  have demand : eval Round.program.library mid (env ++ n.env) Stock.anyDemand = .ok (.b false) := by
    have old := Event.Evidence.flip_exact (b := Stock.anyDemand) (.inl rfl) noDemand
    simp only [Stock.anyDemand,empty,E.size,E.eq,E.n,eval.eq_1,no,f,eval.eq_3,eval.eq_4,
      eval.eq_5,readAt,agree "demands" (by decide),Bool.not_true] at old ⊢
    exact old
  rw [tailValue,Death.eval_cond winner,if_pos rfl,Death.eval_cond demand,if_neg (by decide)] at value
  rw [f,eval.eq_3,readAt,agree "phase" (by decide),phase_at e.mem] at value
  exact actual.trans (need_hit value).symm

theorem Transit.anchor_step (e : Transit s t l n env g out)
    (before : Anchored s) : Anchored t := by
  intro p ks location k member pc
  have shape := List.all_eq_true.mp (List.all_eq_true.mp anchor_graph _ e.mem) (g,out) e.entry
  simp only [e.jump pc] at shape
  have check : anchor n.node g k p ks = true := List.all_eq_true.mp shape (p,ks) location
  simp only [anchor,List.contains_iff_mem.mpr member,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at check
  rcases check with (lit|⟨⟨⟨rfl,ended⟩,pre⟩,written⟩)|⟨kept,source|tested⟩
  · exact Friendly.Evidence.Phase.starts_at e.run e.bound lit
  · obtain ⟨_,_,value,actual,_⟩ := commit_observation e.run e.bound pre (Agree.containsWrite_mem written)
    have yes := starts_yes ended e.guard
    have same : ∀ snap, eval Round.program.library snap (env ++ n.env) Friendly.isEnd = .ok (.b true) := by
      intro snap
      simpa only [Friendly.isEnd,Round.isEnd,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
        eval.eq_2,eval.eq_1] using yes
    rw [onEnd,Death.eval_cond (same _),if_pos rfl,txt,E.key,eval.eq_1] at value
    cases value
    exact actual
  · exact (e.tail_keep kept).trans (before _ _ location _ (List.contains_iff_mem.mp source) e.pc)
  · obtain ⟨_,h,term⟩ := equal_values (ends_yes tested e.guard)
    rw [txt,E.key,eval.eq_1] at term
    cases term
    rw [f,eval.eq_3,readAt,phase_at e.mem] at h
    exact (e.tail_keep kept).trans (need_hit h)

theorem anchored {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Anchored s := by
  induction reach with
  | initial =>
    intro p ks location k used pc
    have key := same_pc (pc.symm.trans (Finale.initial_control init).2)
    subst k
    have impossible : zones.all (fun z => !z.2.contains "首队长") = true := by decide
    have miss : (!ks.contains "首队长") = true := List.all_eq_true.mp impossible _ location
    rw [List.contains_iff_mem.mpr used] at miss
    cases miss
  | extend prev edge h =>
    obtain ⟨_,_,_,_,e⟩ := transit verified init prev edge
    exact e.anchor_step h

theorem at_five {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt "五任意") :
    s.now.lookup "phase" = some (.key "文本" "5") :=
  anchored verified init reach "5" _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩) _ (by decide) pc

theorem at_six {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt "六友好") :
    s.now.lookup "phase" = some (.key "文本" "6") :=
  anchored verified init reach "6" _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩) _ (by decide) pc

theorem at_nine {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt "九任意") :
    s.now.lookup "phase" = some (.key "文本" "9") :=
  anchored verified init reach "9" _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩) _ (by decide) pc

end Rule.Progress
