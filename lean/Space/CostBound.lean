import Space.CostTrace

namespace Rule.Space.Cost
open Rule.Control Rule.Machine

/-- 另一种证明证书，直接检查所有实际自动出口的严格上界。
    单独判断自动下降，不替代 verify 的目标存在检查或 certify 的全依赖认证。 -/
def bounds (p : Program) (t : Table) : Bool :=
  p.nodes.all fun n => match n.offer with
    | .auto => n.effect.exits.all fun e =>
      decide ((exitShape e.2).cost t < (t.lookup n.key).getD 0)
    | _ => true

theorem bounded_descent {p t s l u} (valid : bounds p t = true)
    (edge : step p s l = .ok u) (auto : l.mode = .auto) :
    stateRank t u < stateRank t s := by
  obtain ⟨n,resolved,legal,run⟩ := Machine.edge_iff.mp edge
  obtain ⟨f,pc,member,key,kind,_,_⟩ :=
    normalized_auto resolved ((Machine.single_mode n legal).symm.trans auto)
  obtain ⟨g,out,env,hit,transfer⟩ := exit_used run
  have all := List.all_eq_true.mp valid n.node member
  rw [kind] at all
  have strict : (exitShape out).cost t < frameCost t f := by
    rw [frameCost,← key]
    exact of_decide_eq_true (List.all_eq_true.mp all (g,out) hit)
  unfold stateRank
  rw [pc]
  exact Nat.lt_of_le_of_lt (transfer_bound t transfer) (Nat.add_lt_add_right strict _)

/-- 从空下界反复传播结构代价。产物必须由 bounds 独立验证。
    每轮只作静态数据推导，不参与游戏运行。 -/
def suggest (p : Program) : Table :=
  let ids := uniq (p.nodes.map Node.key)
  let spec := ids.map fun key => (key,combined p key)
  ids.foldl (fun t _ => spec.map fun (k,s) => (k,s.cost t + 1)) []

end Rule.Space.Cost

namespace Rule.Space.Cost
open Rule.Control Rule.Machine

/-- 对选择和抽取也核验所有目标，避免自动边界掩盖未知地址。 -/
def covers (p : Program) (t : Table) : Bool :=
  let addresses := p.nodes.map Node.key
  p.nodes.all fun n =>
    (t.lookup n.key).isSome && n.effect.exits.all fun e =>
      (exitShape e.2).refs.all addresses.contains

theorem covers_sound {p t} (all : covers p t = true) {n : Node} (member : n ∈ p.nodes) :
    (t.lookup n.key).isSome ∧
    ∀ g out, (g,out) ∈ n.effect.exits → ∀ k ∈ (exitShape out).refs, ∃ d ∈ p.nodes, d.key = k := by
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all n member)
  refine ⟨pair.1,?_⟩
  intro g out hit key ref
  have yes := List.all_eq_true.mp (List.all_eq_true.mp pair.2 (g,out) hit) key ref
  exact List.mem_map.mp (List.contains_iff_mem.mp yes)

end Rule.Space.Cost
