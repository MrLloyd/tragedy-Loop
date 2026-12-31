import Protagonist.ModuleBoardActive

/-! 形成真实 G10.实参中的版图密格及生者修正列表。外层序列次序由
    F1 版图常量和 G5 生者遍历决定，各数量来自同一快照。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 23000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}
  {q : Query} {root t : State} {cap i : Nat}

def tileCounts (p : Panel) := boardNames.map fun z => (z,p.count z "密")
def corrections (p : Panel) (xs : List String) := xs.map fun a => (a,p.count a "绝",p.count a "希")

def tilesExpr :=
  let z := v "版图密格"
  collect "版图密格" Deal.boards (.pair areaT .nat) (z.pair (phys (fromArea z) "密"))

def fixesExpr :=
  let a := v "修正卡"
  collect "修正卡" live (.pair cardT (.pair .nat .nat))
    (a.pair ((pieces a "绝").pair (pieces a "希")))

theorem Board.tile (b : Board s g d r p snap) (valid : a ∈ boardNames)
    (name : env.lookup "版图密格" = some (.key "区域" a)) :
    eval lib snap env (phys (fromArea (v "版图密格")) "密") = .ok (.n (p.count a "密")) := by
  obtain ⟨xs,lk,_⟩ := b.stock
  rw [b.sync.count a "密" _ lk]
  refine Ledger.total_exact (field_now (b.funds.trans lk)) ?_
  intro z m
  let ctx := ("扣加项",Ledger.row z)::("数",V.n m)::env
  have read : eval lib snap ctx (v "版图密格") = .ok (.key "区域" a) := by
    simp [ctx,v,eval.eq_2,List.lookup_cons,name,need]
  have key : eval lib snap ctx (token "密") = .ok (.key "种类" "密") := by rw [token,E.key,eval.eq_1];rfl
  exact eval_at_bin .pair (Ledger.area_value (by decide) read valid) key

theorem Board.tiles (b : Board s g d r p snap) (lib : Library) (env : Row) :
    eval lib snap env tilesExpr = .ok (.many .seq (.pair areaT .nat) ((tileCounts p).map stockRow)) := by
  have boards : eval lib snap env Deal.boards =
      .ok (.many .seq areaT (boardNames.map (V.key "区域"))) := by rw [Deal.boards,eval.eq_1];rfl
  rw [tileCounts,List.map_map]
  refine collect_eval boards ?_
  intro a mem prev
  let ctx := ("版图密格",V.key "区域" a)::("累计." ++ "版图密格",prev)::env
  have arg : eval lib snap ctx (v "版图密格") = .ok (.key "区域" a) := by rw [v,eval.eq_2];rfl
  exact eval_at_bin .pair arg (b.tile mem rfl)

theorem Board.adjustments (b : Board s g d t.now p snap)
    (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (link : Ledger.LiveLink lib) (env : Row) :
    ∃ xs, eval lib snap env fixesExpr =
        .ok (.many .seq (.pair cardT (.pair .nat .nat)) ((corrections p xs).map modRow)) ∧
      xs.Perm p.living := by
  obtain ⟨xs,read,perm⟩ := b.people init reach link env
  refine ⟨xs,?_,perm⟩
  rw [corrections,List.map_map]
  refine collect_eval read ?_
  intro a mem prev
  have valid := listed dec init ((b.sites.listed dec init reach).active (perm.subset mem))
  let ctx := ("修正卡",V.key "卡" a)::("累计." ++ "修正卡",prev)::env
  have arg : eval lib snap ctx (v "修正卡") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  exact eval_at_bin .pair arg (eval_at_bin .pair (b.counter valid (by decide) arg "绝")
    (b.counter valid (by decide) arg "希"))

end Joint.ModuleSupport.Real
