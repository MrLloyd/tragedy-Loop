import Inverse.RecoverPlanSelect

namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 13000
set_option maxHeartbeats 1800000

private def isRole : V → Bool
  | .pair _ (.pair _ (.pair (.key _ k) _)) => k != "平民"
  | _ => false

private theorem roles_real : (items Constants.identities).all isRole = true := by decide +kernel

private theorem identity_link : Linked allocLib "F1.身份" "_单位"
    (inScope Constants.identities Constants.identityT) := ⟨_,_,rfl,rfl,rfl⟩

private theorem ids_eq (s : Snapshot) (env : Row) :
    eval allocLib s env identities = eval Casting.library s [] identities := by
  simp only [identities,expr,eval.eq_9,E.b,eval.eq_1]; rfl

private theorem given_eq (s : Snapshot) (env : Row) :
    eval allocLib s env supplied = eval Casting.library s [] supplied := by
  simp only [supplied,expr,eval.eq_9,E.b,eval.eq_1]; rfl

variable {r : Row} {p : Plan} {m : String} {cards : List V} {ns : List String}

def OutsideRead (r : Row) (cards : List V) (n : String) : Prop :=
  ∃ row ∈ cards, cardName row = "局外人" ∧ ∃ raw,
    eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw) ∧
    eval allocLib (validView r) (cardEnv raw row (.b true)) assignedFace.first =
      .ok (.key "身份" n) ∧
    eval allocLib (validView r) (cardEnv raw row (.b true)) (no (present assignedFace.second)) =
      .ok (.b true)

theorem outside_role (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) (has : "局外人" ∈ ns) :
    ∃ n ∈ p.outside, OutsideRead r cards n := by
  obtain ⟨y,x,b,a,z,rs,ids,given,ss,h,t,rfl⟩ := plan
  obtain ⟨raw,ev,_,_⟩ := allocation_slots t.slotTable
  obtain ⟨row,mem,key⟩ := List.mem_map.mp (order.mem_iff.mpr has)
  obtain ⟨tag,tail,rfl,kt,_⟩ := typed_pair ((legal_roster valid read).2 row mem)
  obtain ⟨who,rfl⟩ := typed_key kt
  change who = "局外人" at key
  subst who
  let card := V.pair (.key "卡" "局外人") tail
  let env := cardEnv raw card (.b true)
  have ok := allocation_each valid read ev _ mem
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  rw [Death.eval_cond (is_standard ((legal_roster valid read).2 _ mem) r raw (.b true)),
    if_neg (by simp [cardName,standard])] at test
  have special : eval allocLib (validView r) env (assignedCard.first.eq (Casting.card "模仿犯")) =
      .ok (.b false) := by
    simp [env,card,assignedCard,v,E.first,eval.eq_2,eval.eq_4,cardEnv,List.lookup_cons,Rule.need,
      E.eq,Casting.card,E.key,eval.eq_1,eval.eq_5,Unary.apply,Binary.apply,Bind.bind,
      Except.bind,Pure.pure,Except.pure]
  change eval allocLib (validView r) env specialCheck = _ at test
  rw [specialCheck,Death.eval_cond special,if_neg (by decide)] at test
  have single := checked_each test _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  have pick := checked_each test _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  have orig := checked_each test _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  have plus := checked_each test _ (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
  obtain ⟨_,_,u,_,query,hu,eq⟩ := any_witness pick
  have actual := query
  rw [identities,unit_call identity_link] at actual
  have real := List.all_eq_true.mp roles_real _ (presented actual (x := u) ⟨_,_,_,rfl,hu⟩).1
  obtain ⟨_,eview,_,decoded⟩ := t.identityTable
  rw [ids_eq,eview] at query
  cases query
  obtain ⟨s,hs,how⟩ := decode_mem decoded hu
  unfold isRole at real
  split at real <;> try contradiction
  rename_i k1 k2 sort k more
  change Except.ok k = _ at how
  have eqKey := Except.ok.inj how
  subst s
  obtain ⟨_,left,right⟩ := equal_values eq
  simp only [idName,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
    beq_self_eq_true,Rule.need,Unary.apply,Bind.bind,Except.bind] at left
  cases left
  have kind : sort = "身份" := by
    have shape := (presented actual (x := .pair k1 (.pair k2 (.pair (.key sort k) more)))
      ⟨_,_,_,rfl,hu⟩).1
    have all : (items Constants.identities).all (fun a => match a with
      | .pair _ (.pair _ (.pair (.key cat _) _)) => cat == "身份" | _ => false) = true :=
      by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp all _ shape)
  subst sort
  have direct : eval allocLib (validView r) env assignedFace.first = .ok (.key "身份" k) := by
    simp [assignedFace,faceOf,assignedCard,castFace,Casting.get,v,E.first,E.second,
      common,Casting.single,E.pair,role,E.key,eval.eq_1,eval.eq_4,eval.eq_5,eval.eq_2,List.lookup_cons] at right ⊢
    exact right
  refine ⟨k,?_,card,mem,rfl,raw,ev,direct,single⟩
  change k ∈ PlanCoverage.outside m ids given
  simp [no,E.has,eval.eq_4,eval.eq_5,given_eq,supplied_raw t.suppliedTable,direct,Binary.apply,
    Unary.apply,Bind.bind,Except.bind,List.contains_iff_mem] at orig
  have ht : ¬ (m = "BTX+" ∧ k = "因果残片") := by
    rintro ⟨rfl,rfl⟩
    simp [no,both,moduleIs,role,E.key,E.eq,eval.eq_4,eval.eq_5,eval.eq_6,eval.eq_1,
      field_now h.modKey,direct,Unary.apply,Binary.apply,Bind.bind,Except.bind,
      Pure.pure,Except.pure] at plus
  exact List.mem_filter.mpr ⟨hs,Bool.and_eq_true_iff.mpr
    ⟨by simp [real,orig],by simp only [Bool.not_eq_true',← Bool.not_eq_true,
      Bool.and_eq_true,beq_iff_eq];exact ht⟩⟩

/-- 未选择 LL.R9 且无需十周年覆盖时，连同局外人和复制目标直接恢复分配。 -/
theorem select_regular (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) (noKey : "LL.R9" ∉ p.x) (other : m ≠ "BTX+") :
    ∃ outside dist, Selects ns p dist ∧ Selected r cards ns p outside dist ∧
      (∀ k, outside = some k → OutsideRead r cards k) := by
  by_cases out : "局外人" ∈ ns
  · obtain ⟨k,hk,real⟩ := outside_role valid plan read order out
    have ho : OutsideChoice ns p (some k) := by simp [OutsideChoice,out,hk,noKey]
    obtain ⟨d,s,h⟩ := select_without_cover valid plan read order ho other
    exact ⟨some k,d,s,h,fun _ e => Option.some.inj e ▸ real⟩
  · obtain ⟨d,s,h⟩ := select_plain valid plan read order out noKey other
    exact ⟨none,d,s,h,by simp⟩


end Inverse.RecoverPlan
