import Rules.ProgressRevisitFive

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

open Rule.Progress (openRoom returnsTo SameReading still_step singleWrite)

def pendingKeys := ["友好发动","友好提交","友好后段","异界复活","异界提交","异界死时",
   "异界死时提交","异界死时尾","异界死时再","友好续行","妹妹内调","忍者替换","公开异规",
   "转附","学者调槽","调槽提交","调槽尾","友好复活","友好复活提交","复活尾",
   "七调用","友好续成","友好续提交","友好续尾"] ++ Phase.sharedKeys

def condUses := E.cond otherwiseDone nextUses (f "friendUses")
def keepUses (n : Node) (g : E) :=
  stableField n "friendUses" || (sameE g (no otherwiseDone) && singleWrite n "friendUses" condUses)
def addUses (n : Node) (g : E) :=
  singleWrite n "friendUses" nextUses || (sameE g otherwiseDone && singleWrite n "friendUses" condUses)

/-- 仅为予以验算的路径分类，拒绝和妹妹各自另证明其实际后继。 -/
def checkUses (n : Node) (g : E) : Target → Bool
  | .jump k => !openRoom n.key || !nearby k ||
    (stableField n "friendTree" &&
      (addUses n g || (keepUses n g &&
       (!pendingKeys.contains n.key || (n.key == "妹妹内调" && k == "拒绝判定") ||
        (pendingKeys.contains k && stableField n "activeUse")))))
  | _ => true

theorem use_graph : program.nodes.all (fun n => n.effect.exits.all (fun pair =>
    checkUses n pair.1 (target pair.2))) := by decide +kernel

theorem charged_only {s t l n env g out k} (e : Transit s t l n env g out)
    (inside : openRoom n.node.key) (pc : t.pc = pcAt k) (next : nearby k) :
    t.now.lookup "friendTree" = s.now.lookup "friendTree" ∧
    (addUses n.node g ∨ (keepUses n.node g ∧ (n.node.key ∈ pendingKeys →
      (n.node.key = "妹妹内调" ∧ k = "拒绝判定") ∨
        (k ∈ pendingKeys ∧ t.now.lookup "activeUse" = s.now.lookup "activeUse")))) := by
  have shape := List.all_eq_true.mp (List.all_eq_true.mp use_graph _ e.mem) (g,out) e.entry
  simp only [e.jump pc,checkUses,inside,next,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at shape
  refine ⟨e.unchanged shape.1,?_⟩
  rcases shape.2 with add|⟨keep,cases⟩
  · exact .inl add
  · refine .inr ⟨keep,fun hit => ?_⟩
    rw [List.contains_iff_mem.mpr hit] at cases
    simp only [Bool.true_eq_false,false_or] at cases
    exact cases.imp_right fun h => ⟨List.contains_iff_mem.mp h.1,e.unchanged h.2⟩

theorem unchanged_uses {s t l n env g out} (e : Transit s t l n env g out)
    (keep : keepUses n.node g) :
    t.now.lookup "friendUses" = s.now.lookup "friendUses" := by
  rcases Bool.or_eq_true_iff.mp keep with steady|cond
  · exact e.unchanged steady
  obtain ⟨eq,write⟩ := Bool.and_eq_true_iff.mp cond
  obtain ⟨_,value,actual⟩ := e.write write
  have guard := e.guard
  rw [sameE_eq eq] at guard
  rw [condUses,Death.eval_cond (unnot guard),if_neg (by decide),f,eval.eq_3,readAt] at value
  have vis : grant program.schema 0 .now "friendUses" = some (seqT recordT) := by decide +kernel
  rw [Rule.Progress.any_view e.mem] at value
  exact actual.trans ((need_hit value).symm.trans (visible_lookup vis _))

theorem added_uses {s t l n env g out} (e : Transit s t l n env g out)
    (added : addUses n.node g) :
    ∃ value, eval program.library (atPoint s 0) (env ++ n.env) nextUses = .ok value ∧
      t.now.lookup "friendUses" = some value := by
  rcases Bool.or_eq_true_iff.mp added with always|cond
  · obtain ⟨v,value,actual⟩ := e.write always
    rw [Rule.Progress.any_view e.mem] at value
    exact ⟨v,value,actual⟩
  obtain ⟨eq,write⟩ := Bool.and_eq_true_iff.mp cond
  obtain ⟨_,value,actual⟩ := e.write write
  have guard := e.guard
  rw [sameE_eq eq] at guard
  rw [condUses,Death.eval_cond guard,if_pos rfl,Rule.Progress.any_view e.mem] at value
  exact ⟨_,value,actual⟩

end Rule.Friendly.Evidence.Gift
