import Protagonist.ModulePlacedRequest

/-! 密钥判定的前后等价。虚拟尸体、丧尸和杀人狂的修正绝不产生或覆盖密钥。 -/
namespace Joint.ModuleSupport.Delta.Announcement
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin Rule.Friendly Notice
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

def keyV := V.key "身份" "密钥"

theorem tested {k} (read : eval lib snap env disclosedRole = .ok (.key "身份" k)) :
    k = "密钥" ↔
      eval lib snap env (isVirtual disclosureName) = .ok (.b false) ∧
      eval lib snap env bare = .ok keyV := by
  rw [disclosedRole] at read
  rcases or_cond read with ⟨virtual,value⟩|⟨real,value⟩
  · simp only [virtual,reduceCtorEq,V.b.injEq,Except.ok.injEq,false_and,iff_false]
    intro eq
    subst k
    rcases Event.Bound.cond_result value with x|x <;>
      simp [role,E.key,eval.eq_1,Pure.pure,Except.pure] at x
  simp only [real,true_and]
  rw [Deal.current,eval.eq_7] at value
  obtain ⟨obj,arg,inner⟩ := ok_bind value
  rw [eval.eq_7] at inner
  obtain ⟨face,base,roleAt⟩ := ok_bind inner
  rw [bare,Death.eval_at_bind arg,base,Except.ok.injEq]
  rcases or_cond roleAt with ⟨virus,kill⟩|⟨_,other⟩
  · simp [role,E.key,eval.eq_1,Pure.pure,Except.pure] at kill
    subst k
    simp only [show "杀人狂" ≠ "密钥" by decide, false_iff]
    intro yes
    subst face
    rcases or_cond (checked_both virus).2 with ⟨positive,_⟩|⟨_,opposite⟩
    · have bad := (checked_both positive).1
      simp [E.eq,role,v,E.key,eval.eq_5,eval.eq_2,eval.eq_1,List.lookup_cons,need,
        Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure,keyV] at bad
    · have bad := (checked_both (checked_both (checked_both opposite).2).2).1
      simp [E.has,klist,v,eval.eq_5,eval.eq_2,eval.eq_1,List.lookup_cons,need,
        Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure,keyV] at bad
  rcases or_cond other with ⟨zombie,corpse⟩|⟨_,ok⟩
  · simp [role,E.key,eval.eq_1,Pure.pure,Except.pure] at corpse
    subst k
    simp only [show "丧尸" ≠ "密钥" by decide, false_iff]
    intro yes;subst face
    have bad := (checked_both (checked_both (checked_both zombie).2).2).1
    simp [E.has,klist,v,eval.eq_5,eval.eq_2,eval.eq_1,List.lookup_cons,need,
      Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure,keyV] at bad
  rw [v,eval.eq_2] at ok
  have x : face = V.key "身份" k := Except.ok.inj ok
  rw [x];simp [keyV]

theorem roles_equal {out : Snapshot} {r : Row}
    (full : Complete program.schema mid) (later : Complete program.schema out)
    (same : EqualOn (Rule.Source.view mid) (Rule.Source.view out) baseKeys) :
    Trigger active_lib (Rule.Source.view mid) active_env ↔
      Trigger program.library (Rule.Source.view out) r := by
  obtain ⟨k,left⟩ := role_at full
  obtain ⟨_,right,typed⟩ := read_total (env := r) (e := disclosedRole) (ty := roleT)
    later closed310 rfl
  obtain ⟨p,rfl⟩ := typed_key typed
  have bare' {e} (ok : transferable baseKeys [] e = true) :=
    paired (l:=active_env) (r:=r) same (fun _ h => same _ (by cases List.mem_singleton.mp h;decide))
      (by intro _ m;contradiction) ok
  have asks' := paired (l:=active_env) (r:=r)
    (s := Rule.Source.view mid) (t := Rule.Source.view out)
    (fun _ h => same _ (by cases List.mem_singleton.mp h;decide))
    (fun _ h => same _ (by cases List.mem_singleton.mp h;decide))
    (by intro _ m;contradiction) tests.2.2
  simp only [Trigger,left,right,Except.ok.injEq,V.key.injEq,true_and,tested left,tested right,
    asks',bare' tests.1,bare' tests.2.1]

end Joint.ModuleSupport.Delta.Announcement
