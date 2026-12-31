import Protagonist.ModuleUseCompleted
import Protagonist.ModuleBoardStock
import Protagonist.ModulePlacedRoles

/-! 正式 G7.无视 的特性只能来自同模组、同身份的制作目录，不跨配置合并。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Rule.Progress (equal_values)
variable {mode : String}

def TraitsOf (mode title : String) (flags : V) :=
  ∀ k, Has (.key "特性" k) flags → k ∈ traits mode title

theorem trait_line {item input flags prev : V} {base : Row}
    (seen : snap.now.lookup "m" = some (.key "模组" mode))
    (ids : eval Plot.giftLib snap env identities = .ok input)
    (hit : Has item input)
    (role : base.lookup "所查身份" = some (.key "身份" title))
    (matched : eval Plot.giftLib snap (("身份项",item)::("特性列",prev)::base)
      ((idName (v "身份项")).eq (v "所查身份")) = .ok (.b true))
    (run : eval Plot.giftLib snap (("身份项",item)::("特性列",prev)::base)
      (idTraits (v "身份项")) = .ok flags) : TraitsOf mode title flags := by
  have located : locate Plot.fsIds.key Plot.giftLib =
      some (Plot.fsIds,Event.Evidence.suffix Plot.giftLib Plot.fsIds.key) := rfl
  obtain ⟨_,_,body⟩ := Event.Bound.call_result located ids
  obtain ⟨_,_,src,inside,test⟩ := Agree.kept body hit
  rw [eval.eq_1] at src; cases src
  obtain ⟨_,name,which⟩ := equal_values test
  rw [field_now seen] at which;cases which
  rw [E.first,eval.eq_4,v,eval.eq_2] at name
  cases item <;> try contradiction
  cases name
  rename_i tail
  obtain ⟨_,key,current⟩ := equal_values matched
  have now : eval Plot.giftLib snap (("身份项",V.pair (.key "模组" mode) tail)::("特性列",prev)::base)
      (v "所查身份") = .ok (.key "身份" title) := by
    rw [v,eval.eq_2,List.lookup_cons,List.lookup_cons]
    simp [role,need]
  rw [now] at current; cases current
  simp only [idName,E.first,E.second,eval.eq_4,v,eval.eq_2] at key
  cases tail <;> try contradiction
  rename_i value
  cases value <;> try contradiction
  cases key
  rename_i group
  simp only [idTraits,E.second,eval.eq_4,v,eval.eq_2] at run
  cases group <;> try contradiction
  cases run
  intro k mem
  obtain ⟨_,_,ys,h,term⟩ := mem
  subst_vars
  obtain ⟨_,_,xs,eq,yes⟩ := inside
  have table : Make.table Constants.identities = xs := by rw [eq];rfl
  rw [traits,table]
  refine List.mem_flatMap.mpr ⟨_,yes,?_⟩
  simp only [beq_self_eq_true,Bool.true_and,if_true,Make.table]
  exact List.mem_filterMap.mpr ⟨_,term,rfl⟩

theorem flags_of {flags : V}
    (seen : snap.now.lookup "m" = some (.key "模组" mode))
    (role : env.lookup "所查身份" = some (.key "身份" title))
    (run : eval Plot.giftLib snap env Plot.identityFold = .ok flags) :
    TraitsOf mode title flags := by
  rw [Plot.identityFold,eval.eq_8] at run
  obtain ⟨_,src,fold⟩ := ok_bind run
  split at fold <;> try contradiction
  rw [E.empty,eval.eq_1] at fold
  refine Agree.accumulates (TraitsOf mode title) ?_ fold ?_
  · rintro k ⟨_,_,_,eq,h⟩
    cases eq;contradiction
  intro prev x result mem before next
  rcases Rule.Progress.or_cond next with ⟨matched,raw⟩|⟨_,prior⟩
  · exact trait_line seen src ⟨_,_,_,rfl,mem⟩ role matched raw
  rw [v,eval.eq_2] at prior
  cases prior
  exact before

end Joint.ModuleSupport.Notice.Use
