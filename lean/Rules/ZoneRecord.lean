import Rules.ZoneChoice
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine

def proofRow (places : List V) (id : V) := V.pair id (.many .seq placeT places)
def evidence (left places : List V) := left.map (proofRow places)

theorem primary {xs p left right places} (choice : Choice xs p left right places)
    (lib : Library) (s : Snapshot) :
    eval lib s (playEnv left right) placementOwner = .ok (.key "席" p) := by
  cases left with
  | nil => have := choice.positive; contradiction
  | cons x xs =>
    obtain ⟨k,rfl⟩ := owned_from_cards choice.cards x (List.mem_cons_self ..)
    simp [placementOwner,playEnv,play,Casting.get,nth,uniqueCard,seat,action,E.first,E.n,
      E.key,E.pair,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply]

theorem records (lib s left right places) :
    eval lib s (("原合法",.many .seq placeT places)::playEnv left right)
      (collect "放证" play.first witnessT ((v "放证").pair (v "原合法"))) =
      .ok (.many .seq witnessT (evidence left places)) := by
  have same : evidence left places = left.flatMap fun a => [proofRow places a] := by
    unfold evidence; induction left <;> simp_all
  rw [same,collect]
  apply flat_rows (encode := id) (a := instanceT)
  · simp [playEnv,play,v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply]
  intro a _ vs
  refine ⟨(proofRow places a).ty,?_⟩
  simp [v,E.one,E.pair,proofRow,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply]

theorem recorded {lib s left right places prev}
    (old : s.now.lookup "placedAt" = some (.many .seq witnessT prev))
    (same : eval lib s (playEnv left right) (.call "G6.落点" placementOwner) =
      .ok (.many .seq placeT places)) :
    eval lib s (playEnv left right) witness =
      .ok (.many .seq witnessT (prev ++ evidence left places)) := by
  rw [witness,eval.eq_7,same]
  simp only [Bind.bind,Except.bind,E.cat,eval.eq_5,field_now old,records]
  rfl

def CommonCall (lib inner : Library) (name : String) :=
  locate name lib = locate name inner

theorem same_call {lib inner s name a b env env'}
    (same : CommonCall lib inner name) (arg : eval lib s env a = eval inner s env' b) :
    eval lib s env (.call name a) = eval inner s env' (.call name b) := by
  rw [eval.eq_9,eval.eq_9,arg,same]

end Rule.Zone
