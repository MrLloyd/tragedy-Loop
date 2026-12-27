import Inverse.Cutoff

/-! 首盘截点的消息层。对齐 docs/inverse/opening-rules.md 第 1 节。
    在规则值上识别收件人和手牌种类，不限制手牌内容或张数。 -/
namespace Inverse.Hand
open Rule Rule.Machine Rule.Space.Cost

def values : V → List V
  | .many _ _ xs => xs
  | _ => []

def Item (i : String) (x : V) : Prop :=
  ∃ who args group, x = .pair who (.pair (.key "文本" "手牌") args) ∧
    seats who = .ok group ∧ i ∈ group

def Has (i : String) (x : V) : Prop := ∃ row ∈ values x, Item i row

def Received (i : String) (ms : List Message) : Prop :=
  0 < ((project i ms).filter Cutoff.isHand).length

private def one : V → Result Message
  | .pair who (.pair (.key "文本" name) args) => do
    return ⟨← seats who,name,← Machine.keys "文本" args⟩
  | _ => .error "消息类型"

private theorem one_iff {x m} (run : one x = .ok m) (i : String) :
    Item i x ↔ i ∈ m.audience ∧ m.kind = "手牌" := by
  unfold one at run
  split at run <;> try contradiction
  obtain ⟨g,group,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  constructor
  · rintro ⟨_,_,_,eq,hg,hi⟩
    cases eq
    rw [group] at hg
    cases hg
    exact ⟨hi,rfl⟩
  · rintro ⟨hi,name⟩
    dsimp at name
    cases name
    exact ⟨_,_,_,rfl,group,hi⟩

private theorem rows_iff {xs : List V} {ms : List Message} (run : xs.mapM one = .ok ms) (i : String) :
    (∃ x ∈ xs, Item i x) ↔ ∃ m ∈ ms, i ∈ m.audience ∧ m.kind = "手牌" := by
  induction xs generalizing ms with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨m,head,run⟩ := ok_bind run
    obtain ⟨_,tail,run⟩ := ok_bind run
    cases run
    simp [List.mem_cons,or_and_right,exists_or,one_iff head,ih tail]

theorem decoded {v ms} (run : messages v = .ok ms) (i : String) :
    Received i ms ↔ Has i v := by
  unfold messages at run
  split at run <;> try contradiction
  rename_i t xs
  change xs.mapM one = .ok ms at run
  unfold Has
  rw [values,rows_iff run]
  unfold Received project
  simp only [List.length_pos_iff_exists_mem,List.mem_filter,List.mem_map,
    List.contains_iff_mem,Cutoff.isHand,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨m,⟨hm,hi⟩,rfl⟩,hk⟩
    exact ⟨m,hm,hi,hk⟩
  · rintro ⟨m,hm,hi,hk⟩
    exact ⟨_,⟨m,⟨hm,hi⟩,rfl⟩,hk⟩

theorem appended {a b v} (run : Binary.apply .append a b = .ok v) (i : String) :
    Has i v ↔ Has i a ∨ Has i b := by
  cases a <;> try contradiction
  cases b <;> try contradiction
  cases run
  rename_i k _ _ _ _ _
  cases k <;> simp [Has,values,V.pack,arrange,Space.mem_uniq,List.mem_append,or_and_right,exists_or]

theorem cat {lib s env x y v} (run : eval lib s env (x.cat y) = .ok v) :
    ∃ l r, eval lib s env x = .ok l ∧ eval lib s env y = .ok r ∧
      ∀ i, Has i v ↔ Has i l ∨ Has i r := by
  rw [E.cat,eval.eq_5] at run
  obtain ⟨l,hl,run⟩ := ok_bind run
  obtain ⟨r,hr,both⟩ := ok_bind run
  exact ⟨l,r,hl,hr,appended both⟩

theorem choice {lib s env g x y v} (run : eval lib s env (.cond g x y) = .ok v) :
    eval lib s env x = .ok v ∨ eval lib s env y = .ok v := by
  rw [eval.eq_6] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  split at run <;> try contradiction
  split at run
  · exact .inl run
  · exact .inr run

theorem msg {lib s env who args name v}
    (run : eval lib s env (E.one .seq (Deal.msg who name args)) = .ok v) :
    ∃ g a, eval lib s env who = .ok g ∧
      values v = [.pair g (.pair (.key "文本" name) a)] := by
  rw [E.one,Deal.msg,E.pair,eval.eq_4] at run
  obtain ⟨_,pair,run⟩ := ok_bind run
  rw [eval.eq_5] at pair
  obtain ⟨g,hg,pair⟩ := ok_bind pair
  obtain ⟨_,right,pair⟩ := ok_bind pair
  rw [E.pair,eval.eq_5] at right
  obtain ⟨_,nameEq,right⟩ := ok_bind right
  obtain ⟨a,_,right⟩ := ok_bind right
  rw [Casting.txt,E.key,eval.eq_1] at nameEq
  cases nameEq
  cases right
  cases pair
  cases run
  exact ⟨g,a,hg,rfl⟩

end Inverse.Hand
