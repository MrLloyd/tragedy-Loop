import Protagonist.ModuleTitleFact

/-! 对指定模组精确计算 F1 过滤结果。规则名查找在同一列逐项折叠，
    每次命中都返回该规则对应的正式标题。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


def for_scope (m : String) : V → Bool
  | .pair (.key "模组" c) _ => c == m
  | _ => false

def named (k : String) : V → Bool
  | .pair _ (.pair (.key "规则" c) _) => c == k
  | _ => false

def by_scope (mode : String) := (Rule.Progress.items Constants.rules).filter (for_scope mode)

theorem exact_rules {mode : String}
    (scope : snap.now.lookup "m" = some (.key "模组" mode)) :
    eval Round.program.library snap env rules = .ok (.many .seq Constants.ruleRowT (by_scope mode)) := by
  rw [rules,Rule.Progress.unit_call link,inScope,Casting.keep]
  let xs := Rule.Progress.items Constants.rules
  have eq : by_scope mode = xs.flatMap (fun x => if for_scope mode x then [x] else []) := by
    unfold by_scope
    change xs.filter _ = _
    induction xs with
    | nil => rfl
    | cons x xs ih => cases val : for_scope mode x <;> simp [List.filter_cons,val,ih]
  have base : eval (Rule.Progress.after Round.program.library "F1.规则") snap [("_单位",.b true)]
      (.lit Constants.rules) = .ok (.many .seq Constants.ruleRowT (xs.map id)) := by
    rw [List.map_id,eval.eq_1];rfl
  rw [eq]
  apply flat_rows base
  intro x mem prev
  have form := List.all_eq_true.mp shapes _ mem
  unfold hasSides at form
  split at form <;> try contradiction
  rename_i c key b other
  generalize Rule.Progress.after Round.program.library "F1.规则" = L
  have checked : eval L snap [("目录项",.pair (.key "模组" c) (.pair (.key "规则" key) (.pair (.b b) other))),
      ("累计." ++ "目录项", .many .seq Constants.ruleRowT prev),("_单位",.b true)]
      ((v "目录项").first.eq (f "m")) = .ok (.b (c == mode)) := by
    rw [E.eq,eval.eq_5,field_now scope,E.first,eval.eq_4,v,eval.eq_2]
    change Except.ok (V.b ((V.key "模组" c) == (.key "模组" mode))) = _
    simp only [Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [id_eq]
  change ∃ b, _ = Except.ok (V.many .seq b (if c == mode then [_] else []))
  rw [Death.eval_cond checked]
  cases c == mode
  · exact ⟨Constants.ruleRowT,by rw [E.empty,eval.eq_1];rfl⟩
  · exact ⟨(V.pair (.key "模组" c) (.pair (.key "规则" key) (.pair (.b b) other))).ty,
      by rw [E.one,eval.eq_4,v,eval.eq_2]; rfl⟩

def menu_x := Friendly.argAt Flow.x.second 0

def lookup_step (snap : Snapshot) (env : Row) (prev x : V) :=
  eval Round.program.library snap (("规则名",x)::("查询名",prev)::env)
    (.cond ((Deal.text (ruleId (v "规则名"))).eq menu_x) (ruleTitle (v "规则名")) (v "查询名"))

def Looking (snap : Snapshot) (env : Row) (k : String) : Prop :=
  ∀ prev x, eval Round.program.library snap (("规则名",x)::("查询名",prev)::env) menu_x =
    .ok (.key "文本" k)

theorem lookup_one {mode : String} {x : V} (scope : snap.now.lookup "m" = some (.key "模组" mode))
    (read : Looking snap env k) (mem : x ∈ by_scope mode) (prev : V) :
    (if named k x then
       ∃ name, ModuleSupport.titleOf mode k = some name ∧ lookup_step snap env prev x = .ok (.key "文本" name)
     else lookup_step snap env prev x = .ok prev) := by
  obtain ⟨key,name,b,more,rfl,title⟩ := title_entry (exact_rules (env := env) scope) ⟨_,_,_,rfl,mem⟩ scope
  unfold Looking at read
  unfold lookup_step
  generalize Round.program.library = L at read ⊢
  let r := V.pair (.key "模组" mode) (.pair (.key "规则" key) (.pair (.b b) (.pair (.key "文本" name) more)))
  have checked : eval L snap (("规则名",r)::("查询名",prev)::env)
      ((Deal.text (ruleId (v "规则名"))).eq menu_x) = .ok (.b (key == k)) := by
    rw [E.eq,eval.eq_5,read,Deal.text,eval.eq_4,ruleId,E.first,eval.eq_4,E.second,eval.eq_4,v,eval.eq_2]
    change Except.ok (V.b ((V.key "文本" key) == (.key "文本" k))) = _
    simp only [Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  change (if key == k then ∃ name, ModuleSupport.titleOf mode k = some name ∧ _ else _)
  rw [Death.eval_cond checked]
  cases same : key == k
  · rw [if_neg (by decide)]
    rw [v,eval.eq_2];rfl
  · rw [if_pos rfl]
    exact ⟨_,beq_iff_eq.mp same ▸ title,by rw [ruleTitle,E.first,E.second,E.second,E.second,eval.eq_4,eval.eq_4,eval.eq_4,eval.eq_4,v,eval.eq_2];rfl⟩


theorem lookup_all {mode : String} (scope : snap.now.lookup "m" = some (.key "模组" mode))
    (read : Looking snap env k) {xs : List V} (mem : xs ⊆ by_scope mode)
    {prev out : V} (run : xs.foldlM (lookup_step snap env) prev = .ok out) :
    (if xs.any (named k) then
       ∃ name, ModuleSupport.titleOf mode k = some name ∧ out = .key "文本" name
     else out = prev) := by
  induction xs generalizing prev with
  | nil => cases run;rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,step,tail⟩ := ok_bind run
    have first := lookup_one scope read (mem List.mem_cons_self) prev
    have rest := ih (fun y h => mem (List.mem_cons_of_mem _ h)) tail
    rw [step] at first
    rw [List.any_cons]
    cases later : xs.any (named k)
    · simp only [later,Bool.false_eq_true,↓reduceIte] at rest
      subst out
      simpa only [Bool.or_false,Except.ok.injEq] using first
    · simpa only [later,Bool.or_true] using rest

theorem actual_name {mode : String} (scope : snap.now.lookup "m" = some (.key "模组" mode))
    (read : Looking snap env k) (side : RuleSide mode k false) {out : V}
    (run : eval Round.program.library snap env (Friendly.titleOf menu_x) = .ok out) :
    ∃ name, ModuleSupport.titleOf mode k = some name ∧ out = .key "文本" name := by
  rw [Friendly.titleOf,eval.eq_8,exact_rules scope,txt,E.key,eval.eq_1] at run
  have r : (by_scope mode).foldlM (lookup_step snap env) (.key "文本" "") = .ok out := run
  have got := lookup_all scope read (List.Subset.refl _) r
  have appears : (by_scope mode).any (named k) = true := by
    obtain ⟨rest,mem⟩ := side
    apply List.any_eq_true.mpr
    exact ⟨_,List.mem_filter.mpr ⟨mem,show (mode == mode) = true by simp⟩,
      show (k == k) = true by simp⟩
  rwa [if_pos appears] at got

end Joint.ModuleSupport.Notice
