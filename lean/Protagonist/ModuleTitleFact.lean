import Protagonist.ModuleNoticeBase

/-! 正式规则目录中每个条目的标题与求解器的同模组查表相等。
    只使用 F1.规则的实际求值，保留模组名和规则键。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


def title_test : V → Bool
  | .pair (.key "模组" scope0) (.pair (.key "规则" key) (.pair _ (.pair (.key "文本" name) _))) =>
    ModuleSupport.titleOf scope0 key == some name
  | _ => false

set_option maxHeartbeats 6500000 in
theorem valid_titles : (Rule.Progress.items Constants.rules).all title_test = true := by decide +kernel

theorem link : Linked Round.program.library "F1.规则" "_单位"
    (inScope Constants.rules Constants.ruleRowT) := ⟨_,_,rfl,rfl,rfl⟩

theorem title_entry {x out mode}
    (table : eval Round.program.library snap env rules = .ok out)
    (mem : Has x out) (scope : snap.now.lookup "m" = some (.key "模组" mode)) :
    ∃ key name typ more, x = .pair (.key "模组" mode) (.pair (.key "规则" key)
      (.pair (.b typ) (.pair (.key "文本" name) more))) ∧
      ModuleSupport.titleOf mode key = some name := by
  rw [rules,Rule.Progress.unit_call link] at table
  obtain ⟨key,b,other,rfl,_⟩ := rule_found table mem scope
  have rows := List.all_eq_true.mp valid_titles _ (Rule.Progress.presented table mem).1
  unfold title_test at rows
  split at rows <;> try contradiction
  rename_i e
  cases e
  exact ⟨_,_,_,_,rfl,beq_iff_eq.mp rows⟩

theorem first_name {xs : List String} {key : String}
    (scope : snap.now.lookup "x" = some (.many .seq ruleT (xs.map (V.key "规则"))))
    (hit : eval lib snap env (nth (f "x")) = .ok (.just (.key "规则" key))) :
    xs.head? = some key := by
  rw [nth,eval.eq_5,field_now scope,E.n,eval.eq_1] at hit
  cases xs with
  | nil =>
    change Except.ok (V.null ruleT) = Except.ok (V.just (.key "规则" key)) at hit
    cases hit
  | cons x xs =>
    change Except.ok (V.just (.key "规则" x)) = Except.ok (V.just (.key "规则" key)) at hit
    cases hit
    rfl

def firstX := Casting.keep "公开X" rules Constants.ruleRowT
  ((nth (f "x")).eq (.un .just (ruleId (v "公开X"))))

def firstInfo := collect "规则X" firstX Casting.textT (ruleTitle (v "规则X"))

theorem first_title {mode : String} {xs : List String} {raw}
    (scope : snap.now.lookup "m" = some (.key "模组" mode))
    (side : snap.now.lookup "x" = some (.many .seq ruleT (xs.map (V.key "规则"))))
    (body : eval Round.program.library snap env firstInfo = .ok raw)
    (read : Machine.keys "文本" raw = .ok [title]) :
    xs.head?.bind (ModuleSupport.titleOf mode) = some title := by
  obtain ⟨u,bs,ys,keptRows,rfl,each⟩ := Event.Routes.each_collected body
  have eq := decode_words read
  obtain ⟨row,mem,_,made⟩ := each (.key "文本" title) (by rw [eq]; simp)
  obtain ⟨table,prev,source,valid,selected⟩ :=
    kept (x := row) keptRows ⟨_,_,_,rfl,mem⟩
  obtain ⟨key,name,b,more,rfl,found⟩ := title_entry source valid scope
  obtain ⟨_,head,col⟩ := Rule.Progress.equal_values selected
  simp only [ruleId,ruleTitle,v,E.first,E.second,eval.eq_4,eval.eq_2,List.lookup_cons,
    beq_self_eq_true,need,Unary.apply,Bind.bind,Except.bind,Except.ok.injEq,V.key.injEq] at made col
  obtain ⟨_,rfl⟩ := made
  cases col
  rw [first_name side head]; exact found

end Joint.ModuleSupport.Notice
