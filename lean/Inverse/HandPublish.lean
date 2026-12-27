import Inverse.HandValues

/-! 开局至第一次复原之前，正常流程与放弃流程均不生成手牌。
    发布层添加的盘面及身份差分也不产生手牌。 -/
namespace Inverse.Hand
open Rule Rule.Machine Rule.Space.Cost

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private def empty : V → Bool
  | .many _ _ [] => true
  | _ => false

private def other : Unary → E → Bool
  | .one .seq, .bin .pair _ (.bin .pair (.lit (.key "文本" name)) _) => name != "手牌"
  | _, _ => false

/-- 只检查能流入消息种类的位置。例如参数中的自由文本可恰好为「手牌」。 -/
private def quiet (ks : List String) : E → Bool
  | .lit x => empty x
  | .un op e => other op e
  | .bin op l r => op == .append && quiet ks l && quiet ks r
  | .cond _ l r => quiet ks l && quiet ks r
  | .bind _ _ b => quiet ks b
  | .call k _ => ks.contains k
  | _ => false

private theorem quiet_one {lib s env op e v} (check : other op e = true)
    (run : eval lib s env (.un op e) = .ok v) (i : String) : ¬ Has i v := by
  unfold other at check
  split at check <;> try contradiction
  obtain ⟨_,_,_,items⟩ := msg run
  intro h
  obtain ⟨x,hx,_,_,_,eq,_⟩ := h
  rw [items] at hx
  have bad := (List.mem_singleton.mp hx).symm.trans eq
  cases bad
  simp at check

private theorem quiet_eval {lib s ks}
    (linked : ∀ k ∈ ks, ∀ d ds, locate k lib = some (d,ds) →
      ∀ env v, eval ds s env d.body = .ok v → ∀ i, ¬ Has i v)
    {env e v} (checked : quiet ks e = true) (run : eval lib s env e = .ok v) (i : String) :
    ¬ Has i v := by
  induction e generalizing env v with
  | lit x =>
    change empty x = true at checked
    unfold empty at checked
    split at checked <;> try contradiction
    rw [eval.eq_1] at run
    cases run
    simp [Has,values]
  | var | field | fold => contradiction
  | un op e _ => exact quiet_one checked run i
  | bin op x y ih jh =>
    simp only [quiet,Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨⟨rfl,cx⟩,cy⟩ := checked
    obtain ⟨_,_,hx,hy,result⟩ := cat run
    rw [result]
    exact not_or.mpr ⟨ih cx hx,jh cy hy⟩
  | cond _ x y _ ih jh =>
    have ⟨cx,cy⟩ := Bool.and_eq_true_iff.mp checked
    exact (choice run).elim (ih cx) (jh cy)
  | bind k x b _ ih =>
    rw [eval.eq_7] at run
    obtain ⟨_,_,h⟩ := ok_bind run
    exact ih checked h
  | call k x _ =>
    rw [eval.eq_9] at run
    obtain ⟨_,_,h⟩ := ok_bind run
    split at h <;> try contradiction
    rename_i d ds hit
    exact linked k (List.contains_iff_mem.mp checked) d ds hit _ _ h i

private def roots := ["LL.字母消息","G9.资格消息","G9.作答消息","G9.判定消息","F4.差分","F4.身份变化"]

private theorem closed : roots.all (fun k =>
    (locate k Round.program.library).any (fun p => quiet [] p.1.body)) = true := by
  decide +kernel

private theorem no_hand {s env e v} (checked : quiet roots e = true)
    (run : eval Round.program.library s env e = .ok v) (i : String) : ¬ Has i v := by
  refine quiet_eval ?_ checked run i
  intro k hk d ds hit env v ran j
  have valid := List.all_eq_true.mp closed k hk
  rw [hit] at valid
  exact quiet_eval (ks := []) (by simp) valid ran j

def beforeKeys := ["首队长","轮前","手下初区","字母","商议","决战准备","答题","判定"]

private theorem early : Round.program.nodes.all (fun n =>
    !beforeKeys.contains n.key || quiet roots n.effect.messages) = true := by
  decide +kernel

theorem before_no_hand {s env n v} (node : n ∈ Round.program.nodes) (key : n.key ∈ beforeKeys)
    (run : eval Round.program.library s env n.effect.messages = .ok v) (i : String) :
    ¬ Has i v := by
  have check := List.all_eq_true.mp early n node
  apply no_hand _ run i
  simpa [key] using check

/-- 实际发布表达式只重排额外消息与原消息，不影响任何一席收到手牌与否。 -/
theorem publish {s raw v} (run : eval Round.program.library s [("原消息",raw)]
    Round.program.publish = .ok v) (i : String) : Has i v ↔ Has i raw := by
  change eval _ _ _ History.publish = .ok v at run
  rw [History.publish,eval.eq_7] at run
  obtain ⟨delta,hd,run⟩ := ok_bind run
  obtain ⟨_,_,pair,secret,eq⟩ := cat run
  have nd := no_hand (by decide) hd i
  have ns := no_hand (by decide) secret i
  rw [eq,or_iff_left ns]
  rcases choice pair with left|right
  · obtain ⟨_,_,first,last,both⟩ := cat left
    rw [Casting.v,eval.eq_2] at first last
    change Except.ok raw = Except.ok _ at first
    change Except.ok delta = Except.ok _ at last
    rw [both,← Except.ok.inj first,← Except.ok.inj last,or_iff_left nd]
  · obtain ⟨_,_,first,last,both⟩ := cat right
    rw [Casting.v,eval.eq_2] at first last
    change Except.ok delta = Except.ok _ at first
    change Except.ok raw = Except.ok _ at last
    rw [both,← Except.ok.inj first,← Except.ok.inj last,or_iff_right nd]

end Inverse.Hand
