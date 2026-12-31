import Protagonist.ModuleBoardPlan

/-! 真实 G10.实参调用。序号、虚位逐值保留，不强设无虚位。
    对任意库验证其调用目标、G5 生者定义和对应读权限。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 23000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}
  {q : Query} {root t : State} {cap i : Nat}

structure LinkedPlot (lib : Library) : Prop where
  payload : Linked lib "G10.实参" "_单位" Death.payload
  live : Ledger.LiveLink (after lib "G10.实参")
  plot : ∃ pd, locate Death.plot.key lib = some (Death.plot,pd)

structure AreaAccess (r : Row) (snap : Snapshot) : Prop where
  serial : snap.now.lookup "serial" = r.lookup "serial"
  virtual : snap.now.lookup "virtual" = r.lookup "virtual"

theorem Board.payload {u : State} (b : Board s g d t.now p snap)
    (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (current : Reach Round.program root u)
    (access : AreaAccess u.now snap)
    (link : LinkedPlot lib) (env : Row) :
    ∃ n xs ov ys, eval lib snap env (expr "G10.实参") =
      .ok (.pair (.n n) (data p g.p.y xs ov ys).board) ∧
      u.now.lookup "serial" = some (.n n) ∧ u.now.lookup "virtual" = some (coords ov) ∧
      ActualLocations p xs ∧ ys.Perm p.living ∧
      eval (after lib "G10.实参") snap [("_单位",.b true)] Death.living = .ok (coords xs) := by
  let sub := after lib "G10.实参"
  let unit : Row := [("_单位",.b true)]
  obtain ⟨_,serial,typed⟩ := (Invariant.reachable_layout init.1 current).1.1 "serial" _ rfl
  obtain ⟨n,rfl⟩ := typed_nat typed
  obtain ⟨_,virtual,ty⟩ := (Invariant.reachable_layout init.1 current).1.1 "virtual" _ rfl
  obtain ⟨_,rfl,all⟩ := typed_many ty
  obtain ⟨ov,rfl⟩ := coord_rows all
  obtain ⟨xs,active,actual⟩ := b.actual init reach link.live unit
  obtain ⟨ys,fix,perm⟩ := b.adjustments dec init reach link.live unit
  have enabled : eval sub snap unit ((f "y").eq (rule "LL.R2")) = .ok (.b (g.p.y == "LL.R2")) := by
    have key : eval sub snap unit (rule "LL.R2") = .ok (.key "规则" "LL.R2") := by
      rw [rule,E.key,eval.eq_1];rfl
    rw [E.eq,eval_at_bin _ (field_now b.main) key]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq,key_test]
  refine ⟨n,xs,ov,ys,?_,serial,virtual,actual,perm,active⟩
  rw [unit_call link.payload]
  have loc : eval sub snap unit (f "virtual") = .ok (coords ov) := field_now (access.virtual.trans virtual)
  have clock : eval sub snap unit (f "serial") = .ok (.n n) := field_now (access.serial.trans serial)
  exact eval_at_bin .pair clock (eval_at_bin .pair active (eval_at_bin .pair loc
    (eval_at_bin .pair (b.tiles sub unit) (eval_at_bin .pair enabled fix))))

theorem Board.area_plot_at {u : State} (b : Board s g d t.now p snap)
    (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (current : Reach Round.program root u)
    (access : AreaAccess u.now snap)
    (link : LinkedPlot lib) {z : String} (inside : z ∈ boardNames)
    (arg : eval lib snap env x = .ok (.key "区域" z)) :
    eval lib snap env (Death.areaPlot x) = .ok (.n (p.areaPlot g.p.y z)) := by
  obtain ⟨n,xs,ov,ys,read,_,_,actual,perm,_⟩ := b.payload dec init reach current access link env
  obtain ⟨pd,hit⟩ := link.plot
  let d := data p g.p.y xs ov ys
  have second : eval lib snap env (expr "G10.实参").second = .ok d.board := eval_at_un .snd read
  have pair : eval lib snap env (x.pair (expr "G10.实参").second) = .ok (d.arg z) :=
    eval_at_bin .pair arg second
  rw [Death.areaPlot,eval_at_call pair hit,← plot_value g.p.y actual perm ov inside]
  exact plot_exact pd snap z d

theorem Board.area_plot (b : Board s g d t.now p snap)
    (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (access : AreaAccess t.now snap)
    (link : LinkedPlot lib) {z : String} (inside : z ∈ boardNames)
    (arg : eval lib snap env x = .ok (.key "区域" z)) :
    eval lib snap env (Death.areaPlot x) = .ok (.n (p.areaPlot g.p.y z)) :=
  b.area_plot_at dec init reach reach access link inside arg

end Joint.ModuleSupport.Real
