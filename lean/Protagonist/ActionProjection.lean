import Protagonist.Observation

/-! 对 F4 实际发布式做逆向分解。盘差、同批标志和私报三处不产生选择。
    因而完整执行前可以用原消息里的授权实参与组重数约束动作。 -/
namespace Joint.Action
open Rule Rule.Machine Rule.Space.Cost

def relevant (x : Msg) := !(["盘面","同时","身份变化"].contains x.1)

/-- 保留消息的授权投影，去掉 F4 自行合入的三种类别。 -/
def receipts (i : String) (ms : List Message) :=
  ((project i ms).map canon).filter relevant

def arity (i : String) (ms : List Message) :=
  (project i ms).countP (fun m => m.1 == "选择")

private def Extra (x : V) : Prop :=
  ∃ a k b, x = .pair a (.pair (.key "文本" k) b) ∧
    k ∈ ["盘面","同时","身份变化"]

private def Silent (v : V) : Prop :=
  ∃ t xs, v = .many .seq t xs ∧ ∀ x ∈ xs, Extra x

private theorem empty_or_msg {lib s env e who k args t v}
    (check : k ∈ ["盘面","同时","身份变化"])
    (hit : eval lib s env (.cond e (.empty .seq t)
      (.one .seq (Deal.msg who k args))) = .ok v ∨
      eval lib s env (.cond e (.one .seq (Deal.msg who k args))
        (.empty .seq t)) = .ok v) :
    Silent v := by
  have emptyCase : eval lib s env (.empty .seq t) = .ok v → Silent v := by
    intro ok
    rw [E.empty,eval.eq_1] at ok
    cases ok
    exact ⟨_,[],rfl,by simp⟩
  have otherCase : eval lib s env (.one .seq (Deal.msg who k args)) = .ok v → Silent v := by
    intro ok
    rw [E.one,eval.eq_4] at ok
    obtain ⟨x,a,b⟩ := ok_bind ok
    cases b
    rw [Deal.msg,E.pair,eval.eq_5] at a
    obtain ⟨i,_,h⟩ := ok_bind a
    obtain ⟨j,q,r⟩ := ok_bind h
    cases r
    rw [E.pair,eval.eq_5] at q
    obtain ⟨m,name,h⟩ := ok_bind q
    obtain ⟨l,_,r⟩ := ok_bind h
    cases r
    rw [Casting.txt,E.key,eval.eq_1] at name
    cases name
    refine ⟨_,[_],rfl,?_⟩
    rintro y hy
    rw [List.mem_singleton.mp hy]
    exact ⟨_,_,_,rfl,check⟩
  rcases hit with ok|ok <;> rw [eval.eq_6] at ok <;>
    obtain ⟨_,_,go⟩ := ok_bind ok <;> split at go <;> try contradiction
  all_goals split at go <;> first | exact emptyCase go | exact otherCase go

set_option maxRecDepth 5000 in
private theorem silent_delta {s env v}
    (h : eval Round.program.library s env (Casting.expr "F4.差分") = .ok v) :
    Silent v := by
  have pos : locate "F4.差分" Round.program.library = some
      (Casting.pureDef "F4.差分" (Casting.seqT Deal.msgT) History.delta,
        Round.program.library.drop 187) := by rfl
  rw [Casting.expr,eval.eq_9,pos] at h
  obtain ⟨b,_,ok⟩ := ok_bind h
  change eval (Round.program.library.drop 187) s [("_单位",b)] History.delta = .ok v at ok
  rw [History.delta,eval.eq_7] at ok
  obtain ⟨_,_,k⟩ := ok_bind ok
  rw [eval.eq_7] at k
  obtain ⟨_,_,j⟩ := ok_bind k
  rw [eval.eq_7] at j
  obtain ⟨_,_,u⟩ := ok_bind j
  exact empty_or_msg (by simp) (.inl u)

set_option maxRecDepth 5000 in
private theorem silent_secret {s env v}
    (h : eval Round.program.library s env (Casting.expr "F4.身份变化") = .ok v) :
    Silent v := by
  have pos : locate "F4.身份变化" Round.program.library = some
      (Casting.pureDef "F4.身份变化" (Casting.seqT Deal.msgT) History.secret,
        Round.program.library.drop 186) := by rfl
  rw [Casting.expr,eval.eq_9,pos] at h
  obtain ⟨b,_,ok⟩ := ok_bind h
  change eval (Round.program.library.drop 186) s [("_单位",b)] History.secret = .ok v at ok
  rw [History.secret,eval.eq_7] at ok
  obtain ⟨_,_,u⟩ := ok_bind ok
  exact empty_or_msg (by simp) (.inl u)

private theorem silent_flag {lib s env ms v}
    (h : eval lib s env (History.simultaneous ms) = .ok v) :
    Silent v := by
  rw [History.simultaneous,eval.eq_7] at h
  obtain ⟨_,_,u⟩ := ok_bind h
  exact empty_or_msg (by simp) (.inr u)

private theorem cat {lib s env p q z}
    (h : eval lib s env (p.cat q) = .ok z) :
    ∃ a b, eval lib s env p = .ok a ∧ eval lib s env q = .ok b ∧
      Binary.apply .append a b = .ok z := by
  rw [E.cat,eval.eq_5] at h
  obtain ⟨a,ha,h⟩ := ok_bind h
  obtain ⟨b,hb,k⟩ := ok_bind h
  exact ⟨a,b,ha,hb,k⟩

/-- 原列只可能整块放在盘差前或后，同批标志和身份变化分别放到首尾。 -/
private theorem shape {s t xs z}
    (h : eval Round.program.library s [("原消息",.many .seq t xs)]
      Round.program.publish = .ok z) :
    ∃ u ys zs, z = .many .seq u (ys ++ xs ++ zs) ∧
      (∀ y ∈ ys, Extra y) ∧ (∀ y ∈ zs, Extra y) := by
  change eval Round.program.library s [("原消息",.many .seq t xs)] History.publish = .ok z at h
  rw [History.publish,eval.eq_7] at h
  obtain ⟨d,hd,outer⟩ := ok_bind h
  obtain ⟨dt,ds,rfl,dd⟩ := silent_delta hd
  rw [eval.eq_7] at outer
  obtain ⟨f,hf,inner⟩ := ok_bind outer
  obtain ⟨a,b,ha,hb,join⟩ := cat inner
  obtain ⟨bt,bs,rfl,bb⟩ := silent_secret hb
  obtain ⟨c,q,hc,hq,left⟩ := cat ha
  obtain ⟨ct,cs,rfl,cc⟩ := silent_flag hc
  simp only [Casting.v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at hq
  cases hq
  rw [eval.eq_6] at hf
  obtain ⟨_,_,k⟩ := ok_bind hf
  split at k <;> try contradiction
  split at k
  · obtain ⟨u,v,e₁,e₂,both⟩ := cat k
    simp [Casting.v,eval.eq_2,List.lookup_cons,need] at e₁ e₂
    cases e₁; cases e₂; cases both; cases left; cases join
    exact ⟨ct,cs,ds ++ bs,by simp [V.pack,arrange],cc,
      fun y hy => (List.mem_append.mp hy).elim (dd y) (bb y)⟩
  · obtain ⟨u,v,e₁,e₂,both⟩ := cat k
    simp [Casting.v,eval.eq_2,List.lookup_cons,need] at e₁ e₂
    cases e₁; cases e₂; cases both; cases left; cases join
    exact ⟨ct,cs ++ ds,bs,by simp [V.pack,arrange],
      fun y hy => (List.mem_append.mp hy).elim (cc y) (dd y),bb⟩

private theorem decoded_append {t xs ys ms}
    (h : messages (.many .seq t (xs ++ ys)) = .ok ms) :
    ∃ a b, messages (.many .seq t xs) = .ok a ∧ messages (.many .seq t ys) = .ok b ∧
      ms = a ++ b := by
  rw [messages,List.mapM_append] at h
  obtain ⟨a,ha,h⟩ := ok_bind h
  obtain ⟨b,hb,h⟩ := ok_bind h
  cases h
  exact ⟨a,b,ha,hb,rfl⟩

private theorem project_append (i : String) (a b : List Message) :
    project i (a ++ b) = project i a ++ project i b := by
  simp [project]

private theorem extra_decode {t xs ms}
    (h : messages (.many .seq t xs) = .ok ms) (ext : ∀ y ∈ xs, Extra y) (i : String) :
    receipts i ms = [] ∧ arity i ms = 0 := by
  induction xs generalizing ms with
  | nil => cases h; simp [receipts,arity,project]
  | cons x xs ih =>
    obtain ⟨a,k,b,rfl,kind⟩ := ext _ List.mem_cons_self
    rw [messages,List.mapM_cons] at h
    obtain ⟨m,one,h⟩ := ok_bind h
    obtain ⟨tail,rest,h⟩ := ok_bind h
    cases h
    have step := ih rest (fun _ hy => ext _ (List.mem_cons_of_mem _ hy))
    obtain ⟨ids,_,one⟩ := ok_bind one
    obtain ⟨args,_,one⟩ := ok_bind one
    cases one
    simp only [receipts,arity,project,List.filter_cons] at step ⊢
    split
    · simp at kind
      simp only [List.map_cons,List.filter_cons,List.countP_cons,step.1,step.2]
      rcases kind with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    · exact step

/-- 只用一条正式发布和两次解码。此结论对每一席同时成立，也适用于空参数选择。 -/
theorem published {s raw wire prior full}
    (pre : messages raw = .ok prior)
    (post : eval Round.program.library s [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok full) (i : String) :
    receipts i full = receipts i prior ∧ arity i full = arity i prior := by
  cases raw <;> try contradiction
  rename_i kind t xs
  cases kind <;> try contradiction
  obtain ⟨u,ys,zs,rfl,front,back⟩ := shape post
  obtain ⟨a,b,ha,hb,rfl⟩ := decoded_append dec
  obtain ⟨l,r,hl,hr,rfl⟩ := decoded_append ha
  change messages (.many .seq u xs) = .ok prior at pre
  rw [pre] at hr
  cases hr
  obtain ⟨x,y⟩ := extra_decode hl front i
  obtain ⟨z,w⟩ := extra_decode hb back i
  simp only [receipts,arity] at x y z w ⊢
  simp only [project_append,List.map_append,List.filter_append,List.countP_append,
    x,y,z,w,List.nil_append,List.append_nil,Nat.zero_add,Nat.add_zero,and_self]

end Joint.Action
