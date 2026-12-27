import Rules.EventProgressRoutes

namespace Rule.Event.Routes
open Casting Deal Deal.Evidence Space.Cost Death
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

def Names := collect "路线标签" path textT (text (v "路线标签"))
def component := selected Names {moves := routes (v "各自") path}
def item := E.cond (Casting.empty (v "各自")) idle component
def followsRoute (rows : List V) (x : V) :=
  ∀ who area, x = V.pair who area → area = dest rows who
def belongs (rows : List V) (p : V) :=
  ∃ a b tail ys, p = .pair a (.pair b (.pair (grid ys) tail)) ∧
    ∀ z ∈ ys, followsRoute rows z
def emitted (rows : List V) (part : V) :=
  ∃ label payload, part = .pair label payload ∧ belongs rows payload

theorem payload {lib s env x move rows}
    (e : eval lib s env (Impact.data {moves := move}) = .ok x)
    (fixed : ∃ ys, eval lib s env move = .ok (grid ys) ∧ ∀ z ∈ ys, followsRoute rows z) :
    belongs rows x := by
  simp only [Impact.data,List.foldr_cons,List.foldr_nil] at e
  obtain ⟨a,_,_,e1,rfl⟩ := pair_run e
  obtain ⟨b,_,_,e2,rfl⟩ := pair_run e1
  obtain ⟨_,tail,run,_,rfl⟩ := pair_run e2
  obtain ⟨ys,table,ok⟩ := fixed
  cases Except.ok.inj (table.symm.trans run)
  exact ⟨a,b,tail,ys,rfl,ok⟩

theorem from_item {lib s env y rows}
    (pairs : Pairs rows) (has : env.lookup "已选路径" = some (grid rows))
    (e : eval lib s env item = .ok y) : emitted rows y := by
  rw [item] at e
  rcases Bound.cond_result e with none | active
  · unfold idle Joint.sure Joint.partOf at none
    obtain ⟨label,p,_,run,rfl⟩ := pair_run none
    refine ⟨label,p,rfl,payload (move := noLoc) run ?_⟩
    refine ⟨[],?_,by simp⟩
    rw [noLoc,E.empty,eval.eq_1]; rfl
  · unfold component selected Joint.choice Joint.partOf at active
    obtain ⟨label,p,names,run,rfl⟩ := pair_run active
    obtain ⟨_,_,_,labels,_⟩ := pair_run names
    obtain ⟨_,_,_,pathOk,_⟩ := each_collected labels
    obtain ⟨u,xs,_,people,_⟩ := each_collected pathOk
    have atRow : env.lookup "各自" = some (.many .seq u xs) := by
      rw [v,eval.eq_2] at people
      cases eq : env.lookup "各自" <;> rw [eq] at people <;> cases people
      rfl
    refine ⟨label,p,rfl,payload (move := routes (v "各自") path) run ?_⟩
    refine ⟨_,read_routes pairs has atRow,?_⟩
    intro z hz who area eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    cases eq
    rfl

theorem selected_moves {lib s env parts}
    (selected : eval lib s env isolationChoice = .ok parts) :
    ∃ rows xs, parts = .many .seq partT xs ∧ ∀ part ∈ xs, emitted rows part := by
  rw [isolationChoice,eval.eq_7] at selected
  obtain ⟨table,built,selected⟩ := ok_bind selected
  obtain ⟨rows,rfl,pairs⟩ := route_pairs built
  change eval lib s (("已选路径",grid rows)::env) (collect "各自" othersByActor partT item) = _ at selected
  obtain ⟨_,_,xs,_,rfl,back⟩ := each_collected selected
  refine ⟨rows,xs,rfl,?_⟩
  intro x hx
  obtain ⟨_,_,_,e⟩ := back x hx
  exact from_item pairs rfl e

theorem component_moves {lib s env parts rows xs ys}
    (partsEq : parts = .many .seq partT xs) (partsOk : ∀ part ∈ xs, emitted rows part)
    (computed : eval lib s env (allMoves (Joint.payloads impactT (.lit parts))) =
      .ok (.many .seq locT ys)) :
    ∀ z ∈ ys, followsRoute rows z := by
  unfold allMoves projectAll at computed
  obtain ⟨_,_,_,list,e,_,back⟩ := flat_trace computed
  cases e
  obtain ⟨_,_,_,table,e,items⟩ := each_collected list
  cases e
  rw [partsEq,eval.eq_1] at table
  cases table
  intro z hz
  obtain ⟨p,hp,_,⟨before,_,_,get⟩,mem⟩ := back z hz
  obtain ⟨x,hx,prev,pick⟩ := items p hp
  obtain ⟨label,payload,rfl,ok⟩ := partsOk x hx
  rw [E.second,eval.eq_4,v,eval.eq_2] at pick
  cases pick
  obtain ⟨a,b,tail,moves,rfl,valid⟩ := ok
  change eval _ _ _ (v "并项").second.second.first = _ at get
  simp only [v,E.second,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,need,
    Bind.bind,Except.bind,Unary.apply] at get
  cases get
  exact valid z mem

theorem isolate_moves {lib s env parts lib' s' env' ys}
    (selected : eval lib s env isolationChoice = .ok parts)
    (computed : eval lib' s' env' (allMoves (Joint.payloads impactT (.lit parts))) =
      .ok (.many .seq locT ys)) : Consistent ys := by
  obtain ⟨rows,xs,h,k⟩ := selected_moves selected
  have graph := component_moves h k computed
  intro a b c left right
  exact (graph _ left _ _ rfl).trans (graph _ right _ _ rfl).symm

end Rule.Event.Routes
