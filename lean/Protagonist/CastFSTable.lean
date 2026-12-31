import Protagonist.CastReset

/-! 仅在证明内展开正式 F2 查询。核签对象含所有有序 FS 结构及暴徒数。 -/
namespace Joint.CastStage.FSTable
open Rule SlotValid
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def testTable (p : Structure) := fsStructure p && fsFronts p

def writeSlots (p : Structure) (slots given : V) : Except String Structure := do
  let .many .seq _ xs := slots | throw "F2.槽 类型不匹配"
  let .many .seq _ ys := given | throw "F2.自带身份 类型不匹配"
  return {p with slots := ← xs.mapM Make.slot, outsiders :=
    (Make.identities "FS").filter fun r =>
      !(ys.contains (.key "身份" r)) && !("FS" == "BTX+" && r == "因果残片")}

def inspect (p : Structure) : Except String Structure := do
  let snap := view (Make.fieldRow "FS" p)
  let xs ← eval (deps.drop 4) snap unitRow slotExpr
  let ys ← eval (deps.drop 5) snap unitRow suppliedExpr
  writeSlots p xs ys

theorem from_query {p q} (loaded : Make.loadSlots "FS" p = .ok q) :
    inspect p = .ok q := by
  have a : locate "F2.槽" library = some (pureDef "F2.槽" (seqT slotT) slotExpr,deps.drop 4) := rfl
  have b : locate "F2.自带身份" library =
      some (pureDef "F2.自带身份" (seqT roleT) suppliedExpr,deps.drop 5) := rfl
  unfold Make.loadSlots at loaded
  obtain ⟨xs,h,r⟩ := SlotBridge.bindOK.mp loaded
  have one := ((root a).mp h).2.2.2.1
  split at r <;> try contradiction
  obtain ⟨ys,k,w⟩ := SlotBridge.bindOK.mp r
  have two := ((root b).mp k).2.2.2.1
  refine SlotBridge.bindOK.mpr ⟨_,one,SlotBridge.bindOK.mpr ⟨_,two,?_⟩⟩
  split at w <;> try contradiction
  exact w

theorem choice {s e} : eval (deps.drop 6) s e chosen =
    eval catalog s unitRow (Casting.keep "目录规则" rules Constants.ruleRowT
      (selected.has (ruleId (v "目录规则")))) :=
  call (d := pureDef "F2.所选" (seqT Constants.ruleRowT) (Casting.keep "目录规则" rules
    Constants.ruleRowT (selected.has (ruleId (v "目录规则"))))) (ds := catalog) rfl

theorem rules_read {s e} : eval catalog s e rules = eval (catalog.drop 3) s unitRow
    (inScope Constants.rules Constants.ruleRowT) :=
  call (d := pureDef "F1.规则" (seqT Constants.ruleRowT)
    (inScope Constants.rules Constants.ruleRowT)) (ds := catalog.drop 3) rfl

theorem contrib_slot {s e} : eval (deps.drop 4) s e contrib =
    eval (deps.drop 6) s unitRow contributionExpr :=
  call (d := pureDef "F2.贡献" (seqT contributionT) contributionExpr) (ds := deps.drop 6) rfl

theorem contrib_given {s e} : eval (deps.drop 5) s e contrib =
    eval (deps.drop 6) s unitRow contributionExpr :=
  call (d := pureDef "F2.贡献" (seqT contributionT) contributionExpr) (ds := deps.drop 6) rfl

theorem identities_read {s e} : eval (deps.drop 4) s e identities =
    eval (catalog.drop 4) s unitRow (inScope Constants.identities Constants.identityT) :=
  call (d := pureDef "F1.身份" (seqT Constants.identityT) (inScope Constants.identities Constants.identityT))
    (ds := catalog.drop 4) rfl

def conforms (p : Structure) := (inspect p).toOption.any testTable
theorem num : (Make.structures "FS").length = 15 := by decide +kernel

end Joint.CastStage.FSTable
