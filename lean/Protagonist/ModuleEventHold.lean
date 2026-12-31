import Protagonist.ModuleEventTag

/-! 逐步保持 310 已选效果的消息标签约束。复原、301、303、314 清空，
    其余覆盖只来自预写 eventSelected 的同一步，先取该冻结值再读尾列。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

def clearBatch := V.many .seq Event.impactT []
def batchShape (n : Node) :=
  frame n "eventBatch" || preReset n "eventBatch" clearBatch ||
  has n "eventBatch" (.lit clearBatch) ||
  (List.range Event.stageCount).any fun i => n.key == Event.address "七段" i

theorem batchShapes : Round.program.nodes.all batchShape = true := by decide +kernel

def FrozenBatch (r : Row) : Prop :=
  ∃ x, r.lookup "eventBatch" = some x ∧ InPath Safe (.each::payloadPath) x

theorem emptyBatch {r : Row} (hit : r.lookup "eventBatch" = some clearBatch) :
    FrozenBatch r := by
  refine ⟨_,hit,?_⟩
  rintro _ ⟨_,_,_,eq,h⟩
  cases eq; contradiction

theorem chosenBatch {s u n l i} (ran : execute Round.program s n l = .ok u)
    (mem : n.node ∈ Round.program.nodes)
    (key : n.node.key = Event.address "七段" i) (hi : i < Event.stageCount) :
    FrozenBatch u.now := by
  obtain ⟨_,patch,q,pre,pick⟩ := choice_data mem key hi
  have write : ("eventBatch",Event.chosenItems) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_cons_self ..
  obtain ⟨env,_,_,bound,_⟩ := taken_exit ran
  obtain ⟨before,mid,val,w,inst,e,look⟩ := commit_lookup ran bound write
  have selected : ("eventSelected",q) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) w selected
  have held : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view mem] at e
  exact ⟨_,look,payload (choice pick usedAt) (field_now held) e⟩

theorem reachableBatch {c root s} (init : Flow.beginGame Round.program Round.extra c = .ok root)
    (prev : Reach Round.program root s) : FrozenBatch s.now := by
  induction prev with
  | initial => exact emptyBatch (initial_field init (by decide) (by decide +kernel) rfl)
  | extend _ edge ih =>
    obtain ⟨n,norm,_,ran⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    have shape := List.all_eq_true.mp batchShapes _ mem
    simp only [batchShape,Bool.or_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at shape
    rcases shape with ((same|pre)|after)|⟨i,hi,key⟩
    · obtain ⟨x,held,ok⟩ := ih
      exact ⟨x,(same_field ran same).trans held,ok⟩
    · exact emptyBatch (cleared ran pre)
    · obtain ⟨_,_,_,bound,_⟩ := taken_exit ran
      obtain ⟨_,_,_,_,_,e,look⟩ := commit_lookup ran bound (containsWrite_mem after)
      rw [eval.eq_1] at e
      cases e
      exact emptyBatch look
    · exact chosenBatch ran mem key hi

theorem columns {lib snap env x ds n out}
    (ok : ∀ y, eval lib snap env x = .ok y → InPath Safe (List.replicate n .right ++ ds) y)
    (read : eval lib snap env (Event.afterCols n x) = .ok out) : InPath Safe ds out := by
  induction n generalizing ds out with
  | zero => exact ok _ read
  | succ n ih =>
    rw [Event.afterCols,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at read
    apply unright _ read
    intro z h
    apply ih _ h
    intro y got
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using ok y got

def notices := flat "公告" Event.batch Deal.msgT (Event.afterCols 18 (v "公告"))

theorem readNotices {lib snap env out} (h : FrozenBatch snap.now)
    (read : eval lib snap env notices = .ok out) : InPath Safe kindPath out := by
  obtain ⟨xs,held,tags⟩ := h
  rw [notices,flat,eval.eq_8] at read
  obtain ⟨_,source,rest⟩ := ok_bind read
  cases Except.ok.inj ((field_now held).symm.trans source)
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine accumulates (InPath Safe kindPath) ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,h⟩
    cases eq; contradiction
  intro prev y z m previous step x here
  rcases Agree.from_cat step here with ⟨_,e,h⟩|⟨_,e,h⟩
  · simp [acc,v,eval.eq_2,List.lookup_cons,need] at e
    cases e
    exact previous x h
  · have selected := tags y ⟨_,_,_,rfl,m⟩
    apply (columns (ds := kindPath) _ e) x h
    intro w same
    rw [v,eval.eq_2] at same
    cases same
    exact selected

end Joint.ModuleSupport.Origin
