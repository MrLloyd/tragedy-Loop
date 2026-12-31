import Protagonist.PlotGrid
import Protagonist.PlotUnique
import Rules.ReachableInvariant

/-! F4 实物格直接来自正式实物表。只在逐项正量且同键唯一时，
    才将查格结果对应到 G3.measure。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space.Cost Rule.Ledger
open Joint.ModuleSupport.Delta
set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

def tokenBody :=
  let a := v "实物"
  (lt (E.n 0) a.second).cond
    (History.cell [txt "实物", text a.first.first, text a.first.second] [text a.second])
    (E.empty .seq History.rowT)

def tokenCoord (x : Count) : Coord × Coord :=
  (["实物",x.1.1,x.1.2],[toString x.2])

theorem token_read {lib snap prev env} {x : Count} (pos : 0 < x.2) :
    eval lib snap (("实物",Ledger.row x)::("累计." ++ "实物",prev)::env) tokenBody =
      .ok (table [tokenCoord x]) := by
  obtain ⟨⟨a,k⟩,n⟩ := x
  change 0 < n at pos
  simp [tokenBody,tokenCoord,History.cell,fields,E.one,E.pair,E.cat,E.empty,E.n,lt,txt,E.key,v,text,
    E.first,E.second,eval,need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Ledger.row,code,Unary.apply,Binary.apply,V.pack,arrange,pos,table,cell,words]
  repeat' constructor

theorem cell_one {k v p} : Has (cell (k,v)) (table [p]) ↔ (k,v) = p := by
  rw [cell_member,List.mem_singleton]

theorem token_cells {snap w xs vals} (sideOk : w ≠ Rule.View.past)
    (display : Display snap w xs)
    (actual : (side snap w).lookup "tokens" = some (cells vals))
    (good : Good (Invariant.entityPlaces (side snap w)) vals) :
    ∀ (k u : Coord), k.head? = some "实物" →
      ((k,u) ∈ xs ↔ ∃ x ∈ vals, (k,u) = tokenCoord x) := by
  obtain ⟨lib,out,evalPart,data⟩ := at_part display (token_part w)
  change eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
    (flat "实物" (.field w "tokens") History.rowT tokenBody) = .ok out at evalPart
  have permit : grant Round.program.schema 310 w "tokens" = some (seqT countT) := by
    cases w <;> first | contradiction | decide +kernel
  have rhs := panel_field sideOk permit actual lib
  intro k u header
  rw [data _ _ header]
  constructor
  · intro hit
    obtain ⟨_,_,prev,_,query,member,part,result⟩ := Power.flat_member evalPart hit
    rw [rhs] at query
    cases query
    obtain ⟨_,_,_,eq,h⟩ := member
    cases eq
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
    rw [token_read (good.domain _ mem).2.1] at part
    cases part
    exact ⟨x,mem,cell_one.mp result⟩
  · rintro ⟨x,m,same⟩
    refine flat_has evalPart rhs ?_ (List.mem_map_of_mem m)
    intro prev next row
    rw [token_read (good.domain _ m).2.1] at row
    cases row
    exact cell_one.mpr same

theorem single_amount {vals : List Count} {q n}
    (single : (vals.map Prod.fst).Nodup) (h : (q,n) ∈ vals) : Ledger.measure q vals = n := by
  induction vals with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp single
    rw [head_measure]
    rcases List.mem_cons.mp h with rfl|member
    · rw [absent fresh,if_pos rfl,Nat.add_zero]
    · have ne : x.1 ≠ q := fun h => fresh (h.symm ▸ List.mem_map_of_mem (f:=Prod.fst) member)
      rw [if_neg ne,Nat.zero_add,ih rest member]

def quoted (n : Nat) : Coord := if n = 0 then ["撤下"] else [toString n]

theorem token_value {snap w xs vals} (sideOk : w ≠ Rule.View.past)
    (display : Display snap w xs) (actual : (side snap w).lookup "tokens" = some (cells vals))
    (good : Good (Invariant.entityPlaces (side snap w)) vals) (z : String) :
    value xs ["实物",z,"密"] = quoted (Ledger.measure (z,"密") vals) := by
  have read := token_cells sideOk display actual good ["实物",z,"密"]
  have account (u) (m : (["实物",z,"密"],u) ∈ xs) : u = quoted (Ledger.measure (z,"密") vals) := by
    obtain ⟨⟨⟨a,k⟩,n⟩,mem,hit⟩ := (read u rfl).mp m
    simp only [tokenCoord,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at hit
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hit
    rw [single_amount good.single mem,quoted,if_neg (Nat.ne_of_gt (good.domain _ mem).2.1)]
  by_cases seen : (z,"密") ∈ vals.map Prod.fst
  · obtain ⟨⟨_,n⟩,mem,eq⟩ := List.mem_map.mp seen
    cases eq
    exact value_of ((account _ ((read [toString n] rfl).mpr ⟨_,mem,rfl⟩)) ▸
      (read [toString n] rfl).mpr ⟨_,mem,rfl⟩) account
  rcases value_mem xs ["实物",z,"密"] ["撤下"] with empty|found
  · rw [value,empty,absent seen,quoted,if_pos rfl]
  exact account _ found

end Joint.Plot
