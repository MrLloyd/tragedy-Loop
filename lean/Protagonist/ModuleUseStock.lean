import Protagonist.ModuleUseSame
import Protagonist.ModuleUseOrigin

/-! 空收支保持各实物格，不要求序列化后的条目顺序不变。 -/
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


open Joint.ModuleSupport.Real Rule.Ledger

theorem same_cells {r : Row} {xs : List Count}
    (crew : Crew r) (old : Good (Invariant.entityPlaces r) xs) (x : Count) (mem : x ∈ xs) :
    Pool.atCell ⟨xs,[],[]⟩ x.1 = [x] := by
  obtain ⟨⟨a,k⟩,n⟩ := x
  obtain ⟨_,valid,whereAt⟩ := old.domain _ mem
  have visible : Pool.visible ⟨xs,[],[]⟩ (a,k) = n := by
    simp only [Pool.visible,Pool.proposed,net,measure_of_mem old.single mem,
      show ∀ a, measure a [] = 0 from fun a => rfl,Nat.sub_zero,Nat.add_zero]
    split
    · rename_i board
      rcases whereAt with card|spot
      · obtain ⟨e,member,hit⟩ := List.mem_filterMap.mp card
        obtain ⟨_,name,rfl⟩ := crew.listed _ member
        simp only [Option.some.injEq,V.key.injEq,true_and] at hit
        subst a
        have disjoint : ∀ x ∈ Deal.boardNames, x ∉ Deal.characterNames := by decide
        exact False.elim (disjoint _ board name)
      · have spot : k = "密" ∧ n ≤ 3 := spot.2
        rw [if_pos spot.1,Nat.min_eq_left spot.2]
    · rfl
  rw [Pool.atCell,visible,if_pos valid]

theorem empty_balance {r : Row} {xs out}
    (crew : Crew r) (old : Good (Invariant.entityPlaces r) xs)
    (seen : Ledger.Reads snap ⟨xs,[],[]⟩)
    (run : eval lib snap env Stock.balances = .ok out) :
    ∃ ys, out = Ledger.cells ys ∧ ys.Perm xs := by
  let b : Pool := ⟨xs,[],[]⟩
  obtain ⟨ys,support,evalled⟩ := balance_exact seen lib env
  have supportOld : Ledger.Support b (xs.map Prod.fst) := by
    exact ⟨old.single,by simp [Pool.affected,b]⟩
  have eq := support_perm (.refl _) (.refl _) support supportOld
  have same : b.post (xs.map Prod.fst) = xs := by
    rw [Pool.post,List.flatMap_map]
    suffices aux : ∀ zs : List Count, zs ⊆ xs → zs.flatMap (fun x => b.atCell x.1) = zs from
      aux xs (List.Subset.refl _)
    intro zs
    induction zs with
    | nil => intros;rfl
    | cons x zs ih =>
      intro h
      rw [List.flatMap_cons,show b.atCell x.1 = [x] from same_cells crew old x (h List.mem_cons_self),
        ih (fun _ m => h (List.mem_cons_of_mem _ m)),List.singleton_append]
  exact ⟨_,Except.ok.inj (run.symm.trans evalled),(eq.flatMap_right b.atCell).trans (List.Perm.of_eq same)⟩

end Joint.ModuleSupport.Notice.Use
