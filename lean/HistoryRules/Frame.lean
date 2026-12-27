import HistoryRules.Address

/-! A2。用实际绑定和批提交构造同标签的后继。两个端点各自在自己的原日志上记账。 -/
namespace HistoryRules
open Rule Rule.Machine Rule.Control Rule.Space.Cost Inverse

namespace Frame

private theorem write_eq {ks x y} (p : Program) (q : Agree ks x y) (pt : Nat)
    (env : Row) (xs : List (String × E))
    (used : ∀ row ∈ xs, deps (index p.library) row.2 ⊆ ks) :
    (xs.mapM fun (k,e) => do return (k,← eval p.library (restrict p.schema pt x) env e)) =
    (xs.mapM fun (k,e) => do return (k,← eval p.library (restrict p.schema pt y) env e)) := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨k,e⟩ := row
    have eq := restrict_eval q p pt env e (used (k,e) List.mem_cons_self)
    simp only [List.mapM_cons,eq,ih (fun _ m => used _ (List.mem_cons_of_mem _ m))]

private theorem chain {α β : Type} {r : Result α} {v : α} (ok : r = .ok v) (f : α → Result β) :
    (r >>= f) = f v := by rw [ok]; rfl

private theorem patch_match {p ks s t} {n : Normal} (c : Covered p ks n.node)
    (q : Agree ks (snapshot s) (snapshot t)) {env raw x}
    (ok : executePatch p s n env = .ok (raw,x)) :
    ∃ y, executePatch p t n env = .ok (raw,y) ∧ Agree ks x y := by
  unfold executePatch at ok ⊢
  obtain ⟨prep,ep,h⟩ := ok_bind ok
  obtain ⟨mid,em,h⟩ := ok_bind h
  obtain ⟨out,eo,h⟩ := ok_bind h
  obtain ⟨ws,ew,h⟩ := ok_bind h
  obtain ⟨u,eu,h⟩ := ok_bind h
  cases h
  have pre_eq := write_eq p q n.node.point env n.node.effect.pre
    (fun row hr => c row.2 (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem hr)))))
  obtain ⟨mid',em',qm⟩ := install_match q em
  have raw_eq := c.eval qm env n.node.effect.messages (by simp [code])
  have patch_eq := write_eq p qm n.node.point env n.node.effect.patch
    (fun row hr => c row.2 (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem hr))))
  obtain ⟨u',eu',qu⟩ := install_match qm eu
  refine ⟨u',?_,qu⟩
  rw [chain (pre_eq.symm.trans ep),chain em',chain (raw_eq.symm.trans eo),
    chain (patch_eq.symm.trans ew),chain eu']
  rfl

private theorem exits_match {p ks nd x y} (c : Covered p ks nd) (q : Agree ks x y)
    (env : Row) :
    (nd.effect.exits.filterM fun (g,_) => do
      truth (← eval p.library (restrict p.schema nd.point x) env g)) =
    (nd.effect.exits.filterM fun (g,_) => do
      truth (← eval p.library (restrict p.schema nd.point y) env g)) := by
  apply filter_eq
  rintro ⟨g,e⟩ m
  have gmem : g ∈ code p.publish nd :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(g,e),m,List.mem_cons_self⟩)
  simp only [c.eval q env g gmem]

private theorem transfer_match {p ks nd x y} (c : Covered p ks nd) (q : Agree ks x y)
    (env : Row) (tail : List Work) {g e} (m : (g,e) ∈ nd.effect.exits) :
    transfer p.library (restrict p.schema nd.point x) env tail e =
    transfer p.library (restrict p.schema nd.point y) env tail e := by
  have eq (v : E) (hv : v ∈ exitCode e) := c.eval q env v
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(g,e),m,List.mem_cons_of_mem _ hv⟩))
  cases e with
  | push | pop => rfl
  | ret u | endGame u => simp only [transfer,eq u (by simp [exitCode])]

private theorem execute_match {p ks a s t u l} {n : Normal} (c : Covered p ks n.node)
    (r : Related a ks s t) (ok : execute p s n l = .ok u) :
    ∃ v, execute p t n l = .ok v ∧ Related a ks u v := by
  unfold execute at ok ⊢
  obtain ⟨extra,bound,h⟩ := ok_bind ok
  obtain ⟨⟨raw,x⟩,ex,h⟩ := ok_bind h
  obtain ⟨rows,checks,h⟩ := ok_bind h
  obtain ⟨⟨g,e⟩,unique,h⟩ := ok_bind h
  obtain ⟨pc,moved,h⟩ := ok_bind h
  obtain ⟨v,pub,h⟩ := ok_bind h
  obtain ⟨ms,decoded,h⟩ := ok_bind h
  cases h
  have q := snapshots r
  obtain ⟨y,ey,qy⟩ := patch_match c q ex
  have eq := exits_match c q (extra ++ n.env)
  have land := transfer_match c q (extra ++ n.env) n.tail
    (filter_subset checks (unique_mem unique))
  have same := c.eval qy [("原消息",raw)] p.publish (by simp [code])
  refine ⟨_,?_,record_match r qy l ms pc⟩
  rw [chain bound,chain ey]
  dsimp only
  rw [chain (eq.symm.trans checks),chain unique]
  dsimp only
  rw [chain (land.symm.trans moved),chain (same.symm.trans pub),chain decoded]
  rfl

theorem step_match {p : Program} {a ks s t l u} (sub : select (table p) s.pc ⊆ ks)
    (r : Related a ks s t) (edge : step p s l = .ok u) :
    ∃ v, step p t l = .ok v ∧ Related a ks u v := by
  obtain ⟨n,norm,mem,exec⟩ := edge_iff.mp edge
  obtain ⟨next,c⟩ := normalize_match r sub norm
  obtain ⟨v,ok,rel⟩ := execute_match c r exec
  exact ⟨v,edge_iff.mpr ⟨n,next,mem,ok⟩,rel⟩

end Frame

/-- 表本身只由固定的规则包构造。每一步按实际控制点选择同址行。 -/
private def rulesIndex := Frame.table Round.program

def stepFields (s : State) : Fields := Frame.select rulesIndex s.pc

theorem related_step {a ks s t l u} (sub : stepFields s ⊆ ks) (r : Related a ks s t)
    (edge : step Round.program s l = .ok u) :
    ∃ v, step Round.program t l = .ok v ∧ Related a ks u v :=
  Frame.step_match sub r edge

theorem related_child {a ks s t u} (sub : stepFields s ⊆ ks) (r : Related a ks s t)
    (m : u ∈ children Round.program s) :
    ∃ v ∈ children Round.program t, Related a ks u v := by
  obtain ⟨l,e⟩ := child_iff.mp m
  obtain ⟨v,ok,rel⟩ := related_step sub r e
  exact ⟨v,child_iff.mpr ⟨l,ok⟩,rel⟩

theorem related_back {a ks s t v} (sub : stepFields s ⊆ ks) (r : Related a ks s t)
    (m : v ∈ children Round.program t) :
    ∃ u ∈ children Round.program s, Related a ks u v := by
  have eq : stepFields t = stepFields s := by rw [stepFields,stepFields,r.pc]
  obtain ⟨u,hu,rel⟩ := related_child (eq.symm ▸ sub) r.symm m
  exact ⟨u,hu,rel.symm⟩

end HistoryRules
