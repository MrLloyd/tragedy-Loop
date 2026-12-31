import Protagonist.CastConfig

/-! 从实际第五阶段人物的技能守卫反查当前身份。不同模组的替代判定
    不能按静态角色名直接忽略，须先穷尽所有可能通过的身份读值。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

def MasterKind (x : V) := x = .key "身份" "主谋" ∨ x = .key "身份" "怪杰" ∨
  x = .key "身份" "深潜者" ∨ x = .key "身份" "无面者"

theorem role_checked {lib s env r k}
    (test : eval lib s (("身份判",r)::env) ((v "身份判").eq (role k)) = .ok (.b true)) :
    r = V.key "身份" k := by
  obtain ⟨_,x,y⟩ := equal_values test
  rw [role,E.key,eval.eq_1] at y
  cases y
  simpa [v,eval.eq_2,List.lookup_cons,need] using x

theorem read_master {lib s env x}
    (test : eval lib s env (Round.skill x "主谋") = .ok (.b true)) :
    ∃ r, eval lib s env (current x) = .ok r ∧ MasterKind r := by
  unfold Round.skill at test
  dsimp only at test
  rw [eval.eq_7] at test
  obtain ⟨r,hit,passed⟩ := ok_bind test
  refine ⟨r,hit,?_⟩
  rcases either_bit passed with a|b
  · exact .inl (role_checked a)
  rcases either_bit b with c|d
  · exact .inr (.inl (role_checked (checked_both c).1))
  rcases either_bit d with e|f
  · exact .inr (.inr (.inl (role_checked e)))
  rcases either_bit f with g|bad
  · exact .inr (.inr (.inr (role_checked (checked_both g).1)))
  · rw [List.foldr,E.b,eval.eq_1] at bad
    cases bad

def commonFace := V.pair (.key "身份" "平民") (.null roleT)
def bare (k : String) := V.pair (.key "身份" k) (.null roleT)

theorem present_face {lib s env r}
    (test : eval lib s env (Deal.lookup "查表里" (f "roleMap") (v "当前对象") common) = .ok r)
    {a} (name : env.lookup "当前对象" = some (.key "卡" a)) :
    r = commonFace ∨ V.pair (.key "卡" a) r ∈ Invariant.items s.now "roleMap" := by
  rw [Deal.lookup,eval.eq_8] at test
  obtain ⟨_,rows,rest⟩ := ok_bind test
  split at rest <;> try contradiction
  obtain ⟨_,ini,fold⟩ := ok_bind rest
  have base : eval lib s env common = .ok commonFace := by
    simp [common,single,role,E.key,E.pair,eval,Bind.bind,Except.bind,Binary.apply,commonFace]
    rfl
  rw [base] at ini
  cases ini
  rw [f,eval.eq_3,readAt] at rows
  let P := fun u => u = commonFace ∨ V.pair (.key "卡" a) u ∈ Invariant.items s.now "roleMap"
  apply Agree.accumulates P (.inl rfl) fold
  intro old x new hx past branch
  rcases or_cond branch with ⟨test,take⟩|⟨_,keep⟩
  · obtain ⟨_,first,other⟩ := equal_values test
    simp [v,eval.eq_2,List.lookup_cons,need,name] at other
    cases other
    simp only [E.first,E.second,v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,
      if_true,need,Bind.bind,Except.bind] at first take
    cases x <;> try contradiction
    cases first
    cases take
    right
    rw [Invariant.items,need_hit rows]
    exact hx
  · simp [v,eval.eq_2,List.lookup_cons,need] at keep
    cases keep
    exact past

def FacesAt (p : Choice) (r : Row) :=
  ∀ a x, V.pair (.key "卡" a) x ∈ Invariant.items r "roleMap" →
    ∃ k, x = bare k ∧ (MasterKind (.key "身份" k) → a ∈ p.holders)

theorem read_face {lib s env k r}
    (test : eval lib s (("表里",bare k)::env)
      (.cond inner (get (v "表里").second (v "表里").first) (v "表里").first) = .ok r) :
    r = .key "身份" k := by
  rcases Event.Bound.cond_result test with x|x <;>
    simp [Casting.get,E.second,E.first,v,eval,List.lookup_cons,need,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure,bare] at x <;> exact x.symm

theorem master_actor {s p a u w z env}
    (faces : FacesAt p s.now)
    (test : eval actLib s (personEnv (.key "卡" a) (.key "区域" z) u w env)
      (Round.skill (v "操作者") "主谋") = .ok (.b true)) : a ∈ p.holders := by
  obtain ⟨r,run,possible⟩ := read_master test
  rw [current,eval.eq_7] at run
  obtain ⟨person,look,run⟩ := ok_bind run
  simp [personEnv,v,eval.eq_2,need,List.lookup_cons] at look
  cases look
  rw [eval.eq_7] at run
  obtain ⟨raw,read,final⟩ := ok_bind run
  rcases Event.Bound.cond_result final with mad|rest
  · rw [role,E.key,eval.eq_1] at mad
    cases mad
    simp [MasterKind] at possible
  rcases Event.Bound.cond_result rest with zombie|prior
  · rw [role,E.key,eval.eq_1] at zombie
    cases zombie
    simp [MasterKind] at possible
  simp [v,eval.eq_2,need] at prior
  cases prior
  rw [dealRole,eval.eq_7] at read
  obtain ⟨face,lookup,front⟩ := ok_bind read
  rcases Event.Bound.cond_result front with covered|plain
  · rw [role,E.key,eval.eq_1] at covered
    cases covered
    simp [MasterKind] at possible
  rcases present_face lookup (a := a) (by simp) with rfl|hit
  · rw [read_face (k := "平民") plain] at possible
    simp [MasterKind] at possible
  obtain ⟨k,rfl,keep⟩ := faces _ _ hit
  exact keep ((read_face plain) ▸ possible)

end Joint.Plot
