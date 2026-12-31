import Protagonist.ModuleEventForce

/-! 沿真实可达前缀证明 eventBan 的唯一可能成员。
    复原和轮末清除覆盖原表，友好提交仅在当前声明精确匹配时写入。 -/
namespace Joint.ModuleSupport.Origin.Ban
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Deal Rule.Deal.Evidence
  Rule.Round Rule.Event.Evidence Rule.Casting Rule.Progress Delta
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {lib : Library} {snap : Snapshot} {env : Row} {x : E} {v : V}
    {root s t : State} {j : Lean.Json}

def good (v : V) := ∀ x, Has x v → x = .key "卡" "手下"
def valid (r : Row) := ∃ v, r.lookup "eventBan" = some v ∧ good v
def append := Friendly.includeWhen "eventBan" (Friendly.explicit "手下") Friendly.actor
def checked (n : Node) :=
  (n.effect.pre ++ n.effect.patch).all fun w =>
    w.1 != "eventBan" || sameE w.2 (.empty .seq cardT) ||
      (sameE w.2 append && n.point == 203)

theorem nodes : program.nodes.all checked = true := by decide +kernel

theorem empty : good (.many .seq cardT []) := by
  rintro x ⟨_,_,_,eq,mem⟩
  cases eq;cases mem

theorem update (prior : valid snap.now) (run : eval lib snap env append = .ok v) : good v := by
  obtain ⟨w,read,before⟩ := prior
  unfold append Friendly.includeWhen at run
  rcases or_cond run with ⟨test,yes⟩|⟨_,no⟩
  · obtain ⟨_,left,right⟩ := equal_values test
    rw [Friendly.byKey,E.pair,eval.eq_5,Casting.card,E.key,eval.eq_1,E.n,eval.eq_1] at right
    cases right
    intro x mem
    obtain ⟨_,first,a⟩ := Source.cast_mem yes mem
    obtain ⟨_,second,b⟩ := Source.cast_mem first a
    rcases Agree.from_cat second b with ⟨_,old,m⟩|⟨_,added,m⟩
    · rw [field_now read] at old
      cases old
      exact before _ m
    · have one := Agree.one_run added m
      rw [Friendly.actor,E.first,eval.eq_4,left] at one
      cases one;rfl
  · rw [field_now read] at no
    cases no;exact before

theorem patch {n : Node} {next : Snapshot} {writes vals}
    (member : n ∈ program.nodes) (part : writes ⊆ n.effect.pre ++ n.effect.patch)
    (run : writesAt program n snap env writes = .ok vals)
    (put : install program.schema n.point snap vals = .ok next)
    (prev : valid snap.now) : valid next.now := by
  by_cases updateAt : "eventBan" ∈ writes.map Prod.fst
  · obtain ⟨⟨_,e⟩,mem,eq⟩ := List.mem_map.mp updateAt
    simp only at eq
    subst_vars
    have valid := List.all_eq_true.mp (List.all_eq_true.mp nodes _ member) _ (part mem)
    simp only [bne_self_eq_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
    obtain ⟨_,code,hit⟩ := written_eval run mem
    refine ⟨_,install_present put hit,?_⟩
    rcases valid with clear|⟨add,pt⟩
    · rw [sameE_eq clear,E.empty,eval.eq_1] at code
      cases code;exact empty
    · rw [sameE_eq add] at code
      have avail : grant program.schema n.point .now "eventBan" = some (seqT cardT) := by
        rw [pt];decide +kernel
      obtain ⟨w,seen,good⟩ := prev
      exact update (snap:=restrict program.schema n.point snap)
        ⟨_,(visible_lookup avail _).trans seen,good⟩ code
  · obtain ⟨w,read,before⟩ := prev
    have eq := writes_names (p:=program) (n:=n) (s:=snap) (env:=env) run
    exact ⟨_,((install_frame put).2.2 "eventBan" (.inl (by rw [eq];exact updateAt))).trans read,before⟩

theorem on_path (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root t) : valid t.now := by
  induction reach with
  | initial =>
    exact ⟨_,initial_field init (k:="eventBan") (by decide) (by decide +kernel) rfl,empty⟩
  | extend prev edge ih =>
    obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
    obtain ⟨_,sent,_⟩ := EffectSupport.delta ran
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init prev norm lab sent
    obtain ⟨_,writes,pre⟩ := h.before
    obtain ⟨_,changes,post⟩ := h.after
    rw [h.recorded ran]
    exact patch h.node (fun _ m => List.mem_append_right _ m) changes post
      (patch h.node (fun _ m => List.mem_append_left _ m) writes pre ih)

end Joint.ModuleSupport.Origin.Ban
