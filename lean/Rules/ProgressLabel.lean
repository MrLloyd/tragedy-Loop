import Rules.ProgressForce
import Rules.AgreeShape
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def tagged (kind : String) : E → Bool
  | .lit (.many .seq _ []) => true
  | .bind _ _ b => tagged kind b
  | .cond _ a b => tagged kind a && tagged kind b
  | .un (.one .seq) (.bin .pair (.bin .pair (.lit (.key k name)) _) _) =>
      k == "文本" && name == kind
  | .bin .append a b => tagged kind a && tagged kind b
  | .fold i a _ (.lit (.many .seq _ [])) (.bin .append (.var k) b) =>
      i != a && k == a && tagged kind b
  | _ => false

def Labelled (tag : String) (u : V) := ∃ args, u = .pair (.key "文本" tag) args

theorem tagged_sound {tag e} (ok : tagged tag e = true) {lib s env u x}
    (run : eval lib s env e = .ok u) (mem : Has x u) :
    ∃ label data, x = .pair label data ∧ Labelled tag label := by
  induction e using tagged.induct generalizing env u with
  | case1 t =>
    rw [eval.eq_1] at run
    cases run
    obtain ⟨_,_,_,eq,mem⟩ := mem
    cases eq
    contradiction
  | case2 name src body ih =>
    rw [tagged] at ok
    rw [eval.eq_7] at run
    obtain ⟨_,_,h⟩ := ok_bind run
    exact ih ok h mem
  | case3 test a b ih ib =>
    rw [tagged,Bool.and_eq_true] at ok
    rw [eval.eq_6] at run
    obtain ⟨_,_,h⟩ := ok_bind run
    split at h <;> try contradiction
    split at h
    · exact ih ok.1 h mem
    · exact ib ok.2 h mem
  | case4 k name args datum =>
    rw [tagged,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rw [eval.eq_4] at run
    obtain ⟨_,row,single⟩ := ok_bind run
    cases single
    obtain ⟨_,_,_,eq,m⟩ := mem
    cases eq
    rw [List.mem_singleton] at m
    subst x
    rw [eval.eq_5] at row
    obtain ⟨_,label,r⟩ := ok_bind row
    obtain ⟨_,_,pair⟩ := ok_bind r
    cases pair
    rw [eval.eq_5,eval.eq_1] at label
    obtain ⟨_,q,r⟩ := ok_bind label
    cases q
    obtain ⟨_,_,inner⟩ := ok_bind r
    cases inner
    exact ⟨_,_,rfl,_,rfl⟩
  | case5 a b ih ib =>
    rw [tagged,Bool.and_eq_true] at ok
    rcases Agree.from_cat run mem with ⟨_,v,h⟩|⟨_,v,h⟩
    · exact ih ok.1 v h
    · exact ib ok.2 v h
  | case6 i a _ t k b ih =>
    simp only [tagged,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨_,_,_,e,seen⟩ := Agree.from_flat ok.1.1 ok.1.2 run mem
    exact ih ok.2 e seen
  | case7 e miss =>
    rw [tagged] at ok <;> first | contradiction | assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
theorem real_tags : tagged "能力" Round.powersTable = true ∧ tagged "友好" Friendly.offered = true :=
  by decide +kernel

theorem projected_tags {lib key arg param body kind} (wire : Linked lib key param body)
    (tags : tagged kind body = true) {env s u x} {name : String}
    (run : eval lib s env (fieldsOf name (.call key arg) Round.optionT) = .ok u)
    (mem : Has x u) : Labelled kind x := by
  obtain ⟨a,xs,ys,source,r,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,m⟩ := mem
  rw [r] at eq
  cases eq
  obtain ⟨z,inList,vs,⟨_,_,_,entry⟩,seen⟩ := back _ m
  rw [eval.eq_9] at source
  obtain ⟨argValue,e,h⟩ := ok_bind source
  obtain ⟨d,tail,hit,_,defn⟩ := wire
  rw [hit] at h
  have rows : eval tail s [(d.arg,argValue)] body = .ok (.many .seq a xs) := by rw [← defn]; exact h
  obtain ⟨label,data,rfl,typed⟩ := tagged_sound tags rows (x := z) ⟨_,_,_,rfl,inList⟩
  simp [E.one,E.first,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,
    Bind.bind,Except.bind,Unary.apply] at entry
  rw [← entry.2.2] at seen
  rw [List.mem_singleton] at seen
  exact seen.symm ▸ typed


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem official_tags :
    Linked Round.program.library "G12.J任意" "_单位" Round.powersTable ∧
    Linked Round.program.library "G7.可声明" "使用者及内调" Friendly.offered :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem acts_label {s env u x}
    (run : eval Round.program.library s env Round.actMenu = .ok u) (mem : Has x u) :
    Labelled "能力" x :=
  projected_tags (name := "能力行") (arg := .b true) official_tags.1 real_tags.1 run mem

theorem friend_label {s env u x}
    (run : eval Round.program.library s env Friendly.fiveMenu = .ok u) (mem : Has x u) :
    Labelled "友好" x :=
  projected_tags (name := "表项") (arg := Friendly.regular (seat "J"))
    official_tags.2 real_tags.2 run mem

theorem end_label {lib s env u x}
    (run : eval lib s env Round.endOption = .ok u) (mem : Has x u) :
    Labelled "结束" x := by
  simp [Round.endOption,Round.singleton,Round.act,Flow.grantOne,E.one,txt,E.key,E.pair,Round.args0,
    E.empty,eval.eq_1,eval.eq_4,eval.eq_5,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Unary.apply,Binary.apply] at run
  obtain ⟨_,_,_,e,m⟩ := mem
  cases run
  cases e
  exact ⟨_,List.mem_singleton.mp m⟩

theorem five_label {s env u x}
    (run : eval Round.program.library s env (Round.endOption.cat (Round.actMenu.cat Friendly.fiveMenu))
      = .ok u) (mem : Has x u) :
    Labelled "结束" x ∨ Labelled "能力" x ∨ Labelled "友好" x := by
  rcases Agree.from_cat run mem with ⟨_,e,h⟩|⟨_,e,h⟩
  · exact .inl (end_label e h)
  rcases Agree.from_cat e h with ⟨_,e,h⟩|⟨_,e,h⟩
  · exact .inr (.inl (acts_label e h))
  · exact .inr (.inr (friend_label e h))

theorem nine_label {s env u x}
    (run : eval Round.program.library s env (Round.endOption.cat Round.actMenu) = .ok u)
    (mem : Has x u) : Labelled "结束" x ∨ Labelled "能力" x := by
  rcases Agree.from_cat run mem with ⟨_,e,h⟩|⟨_,e,h⟩
  · exact .inl (end_label e h)
  · exact .inr (acts_label e h)

end Rule.Progress
