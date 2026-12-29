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

/-- 在返回第五、六阶段的路径上，限次只可能由回应节点改变。 -/
def checkUses (n : Node) : Target → Bool
  | .jump k => !openRoom n.key || !nearby k ||
    (stableField n "friendTree" && (n.key == "拒绝判定" || stableField n "friendUses"))
  | _ => true

theorem use_graph : program.nodes.all (fun n => n.effect.exits.all (fun pair =>
    checkUses n (target pair.2))) := by decide +kernel

theorem charged_only {s t l n env g out k} (e : Transit s t l n env g out)
    (inside : openRoom n.node.key) (pc : t.pc = pcAt k) (next : nearby k) :
    t.now.lookup "friendTree" = s.now.lookup "friendTree" ∧
    (n.node.key = "拒绝判定" ∨ t.now.lookup "friendUses" = s.now.lookup "friendUses") := by
  have shape := List.all_eq_true.mp (List.all_eq_true.mp use_graph _ e.mem) (g,out) e.entry
  simp only [e.jump pc,checkUses,inside,next,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at shape
  exact ⟨e.unchanged shape.1,shape.2.imp_right fun fixed => e.unchanged fixed⟩

def Added (s t : State) (env : Row) : Prop :=
  ∃ value, eval program.library (atPoint s 0) env nextUses = .ok value ∧
    t.now.lookup "friendUses" = some value

theorem response_uses {s t l n env g out r} (e : Transit s t l n env g out)
    (shape : ResponseAt n.node r) :
    (eval program.library (atPoint s n.node.point) (env ++ n.env) r = .ok (.b true) ∧
      t.now.lookup "friendUses" = s.now.lookup "friendUses") ∨
    (eval program.library (atPoint s n.node.point) (env ++ n.env) r = .ok (.b false) ∧
      Added s t (env ++ n.env)) := by
  have pos : ("friendUses",E.cond r (f "friendUses") nextUses) ∈ n.node.effect.patch := by
    rw [shape.2.2.1]; exact List.mem_iff_getElem?.mpr ⟨7,rfl⟩
  obtain ⟨_,ev,actual⟩ := simple_lookup e.run e.bound shape.2.1 pos
  rcases Rule.Progress.or_cond ev with ⟨yes,read⟩|⟨denied,value⟩
  · have vis : grant program.schema n.node.point .now "friendUses" = some (seqT recordT) := by
      rw [shape.1]; decide +kernel
    rw [f,eval.eq_3,readAt] at read
    exact .inl ⟨yes,actual.trans ((need_hit read).symm.trans (visible_lookup vis _))⟩
  · change eval program.library (Rule.Progress.view n.node.point s) (env ++ n.env) nextUses = .ok _ at value
    rw [Rule.Progress.any_view e.mem] at value
    exact .inr ⟨denied,_,value,actual⟩

end Rule.Friendly.Evidence.Gift
