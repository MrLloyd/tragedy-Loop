import Protagonist.ModulePlacedTrigger

/-! G3 新死者既写入死亡集又逐人冻结身份。显露标记为真时反查同一判定。 -/
namespace Joint.ModuleSupport.Delta.KeyDeath
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

def frozenTag (k : String) : Prop := k = "密钥" ∨ k = "深潜者" ∨ k = "无面者"
def named (p : Person) := key p = true ∨ rises p = true

theorem collected {p : Person} {out} (run : eval lib snap env Death.origins = .ok out)
    (inside : Has (orig p) out) (used : named p) :
    (∃ u, eval lib snap env Death.newDeaths = .ok u ∧ Has (.key "卡" p.1) u) ∧
    (∃ r, eval lib snap r (Deal.current (v "本批死者")) = .ok (.key "身份" p.2.1) ∧
      eval lib snap r (v "本批死者") = .ok (.key "卡" p.1)) ∧ frozenTag p.2.1 := by
  obtain ⟨u,xs,ys,source,rfl,items⟩ := Event.Routes.each_collected run
  obtain ⟨_,_,_,eq,mem⟩ := inside;cases eq
  obtain ⟨x,h,prev,row⟩ := items _ mem
  rw [eval.eq_7] at row
  obtain ⟨k,read,r⟩ := ok_bind row
  obtain ⟨a,rest,l,m,pair⟩ := Event.Routes.pair_run r
  rw [v,eval.eq_2] at l
  have ax : x = a := Except.ok.inj l
  subst a
  obtain ⟨b,flags,left,right,pair'⟩ := Event.Routes.pair_run m
  rw [v,eval.eq_2] at left
  have bx : k = b := Except.ok.inj left
  subst b
  obtain ⟨f,g,_,last,pair''⟩ := Event.Routes.pair_run right
  rw [pair',pair''] at pair
  simp only [orig,V.pair.injEq,V.b.injEq] at pair
  rcases pair with ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨⟨_,source,_,_,_,rfl,h⟩,⟨_,read,by rw [v,eval.eq_2];rfl⟩,?_⟩
  rcases used with hit|hit
  · exact .inl (beq_iff_eq.mp hit)
  rw [show p.2.2.2 = true from hit,either] at last
  right
  rcases or_cond last with ⟨on,_⟩|⟨_,on⟩
  · obtain ⟨_,xd,yd⟩ := equal_values on
    rw [v,eval.eq_2] at xd;rw [role,E.key,eval.eq_1] at yd
    exact .inl (V.key.inj (Except.ok.inj (xd.trans yd.symm))).2
  · obtain ⟨_,xd,yd⟩ := equal_values (checked_both on).1
    rw [v,eval.eq_2] at xd;rw [role,E.key,eval.eq_1] at yd
    exact .inr (V.key.inj (Except.ok.inj (xd.trans yd.symm))).2

theorem introduced {x out value} (run : eval lib snap env (Casting.unique x) = .ok out)
    (ok : ∀ v, eval lib snap env x = .ok v → Has value v) : Has value out := by
  rw [Casting.unique,eval.eq_4] at run
  obtain ⟨u,step,done⟩ := ok_bind run
  rw [eval.eq_4] at step
  obtain ⟨y,body,build⟩ := ok_bind step
  obtain ⟨_,_,_,e,seen⟩ := ok _ body
  cases e; cases build; cases done
  exact ⟨_,_,_,rfl,by simp [arrange,Space.mem_uniq,seen]⟩

theorem dead_of {lib' env' out x u}
    (run : eval lib snap env Death.deadAfter = .ok out)
    (read : eval lib' snap env' Death.newDeaths = .ok u) (hit : Has x u) : Has x out := by
  apply introduced run
  intro row src
  apply cat_right src
  intro y got
  have same : eval lib snap env Death.newDeaths = eval lib' snap env' Death.newDeaths := by
    simp only [Death.newDeaths,Death.frozen,E.first,f,eval.eq_4,eval.eq_3]
  rw [same,read] at got;cases got
  exact hit


theorem mz_main {m k} (h : RuleSide m k true) (eq : k = "MZ.R1") : m = "MZ" := by
  have checked : (Rule.Progress.items Constants.rules).all fun
      | .pair (.key _ z) (.pair (.key _ ruleName) _) => ruleName != "MZ.R1" || z == "MZ"
      | _ => true := by decide +kernel
  obtain ⟨_,hit⟩ := h
  simpa [eq] using List.all_eq_true.mp checked _ hit

theorem single_side {m k} (tag : frozenTag k) (mem : k ∈ Real.nativeRoles m) :
    m ≠ "AHR" ∧ m ≠ "MZ" := by
  constructor <;> intro eq <;> subst m <;> rcases tag with rfl|rfl|rfl <;>
    exact (by decide +kernel : _ ∉ Real.nativeRoles _) mem

theorem retained {p : Scope} {m k a r b}
    (sides : Sides m p.plan) (nat : Real.Native m r)
    (tag : frozenTag k) (hit : p.dealt b a r = k) :
    m ≠ "AHR" ∧ ∀ x, p.current x a r = k := by
  have ok : Real.Native m (p.face a r) := by
    rw [Scope.face]
    split
    · exact ⟨by simp [civilian,Real.nativeRoles],fun _ e => by contradiction⟩
    · exact Real.initial_native p nat a
  have front : (p.face a r).front = k := by
    rw [Scope.dealt] at hit
    split at hit
    · rcases tag with rfl|rfl|rfl <;> contradiction
    split at hit
    · cases back : (p.face a r).back with
      | none => rw [back] at hit; exact hit
      | some y =>
        have both := ok.2 y back
        rw [back] at hit
        change y = k at hit
        exact False.elim ((single_side tag (hit ▸ both.1)).1 both.2)
    · exact hit
  obtain ⟨notA,notM⟩ := single_side tag (front ▸ ok.1)
  have none : (p.face a r).back = none := by
    cases h : (p.face a r).back with
    | none => rfl
    | some t => exact False.elim (notA (ok.2 _ h).2)
  have y : p.plan.y ≠ "MZ.R1" := fun eq => notM (mz_main sides.main eq)
  refine ⟨notA,fun x => ?_⟩
  have dealt : p.dealt x a r = k := by simp [Scope.dealt,y,front,none]
  rcases tag with rfl|rfl|rfl <;> simp [Scope.current,dealt]

theorem raw_dealt {z g d r b x a k}
    (tbl : Real.Table z g d r b snap) (name : Real.host a ∈ g.names) (valid : a ∈ characterNames)
    (tag : frozenTag k) (arg : eval lib snap env x = .ok (.key "卡" a))
    (read : eval lib snap env (Deal.current x) = .ok (.key "身份" k)) :
    (exactScope z g d).dealt b a (Real.slot g d a) = k := by
  rw [Deal.current,Death.eval_at_bind arg] at read
  have input : eval lib snap (("当前对象",V.key "卡" a)::env) (v "当前对象") =
      .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  have raw := tbl.dealt name valid (by decide) (by decide) (by decide) input
  rw [Death.eval_at_bind raw] at read
  rcases Event.Bound.cond_result read with x|y
  · simp only [role,E.key,eval.eq_1,Pure.pure,Except.pure,Except.ok.injEq,V.key.injEq,true_and] at x
    rcases tag with rfl|rfl|rfl <;> contradiction
  rcases Event.Bound.cond_result y with y|now
  · simp only [role,E.key,eval.eq_1,Pure.pure,Except.pure,Except.ok.injEq,V.key.injEq,true_and] at y
    rcases tag with rfl|rfl|rfl <;> contradiction
  rw [v,eval.eq_2] at now
  exact (V.key.inj (Except.ok.inj now)).2

end Joint.ModuleSupport.Delta.KeyDeath
