import Space.CostEdges

namespace Rule.Space.Cost
open Rule.Control Rule.Machine

def exitShape : Machine.Exit → Shape
  | .push b => .push b
  | .pop | .ret _ | .endGame _ => .empty

def alternatives : List Shape → Shape
  | [] => .empty
  | s::ss => .branch s (alternatives ss)

theorem alternative_bound (t : Table) {s : Shape} {xs : List Shape} (h : s ∈ xs) :
    s.cost t ≤ (alternatives xs).cost t := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [alternatives,Shape.cost]
    rcases List.mem_cons.mp h with rfl|hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right ..)

/-- 每个地址的所有自动守卫及出口一并计入，不读具体名称或运行时守卫值。 -/
def combined (p : Program) (key : String) : Shape :=
  alternatives ((p.nodes.filter (fun n => n.key == key && n.offer == .auto)).flatMap
    (fun n => n.effect.exits.map (fun e => exitShape e.2)))

def order (p : Program) : List String :=
  let ids := uniq (p.nodes.map Node.key)
  let pairs := ids.map fun k => (k,(combined p k).refs)
  ids.foldl (fun prior _ =>
    prior ++ ((pairs.filter fun (k,refs) =>
      !prior.contains k && refs.all prior.contains).map Prod.fst)) []

def machineSpec (p : Program) : Spec := (order p).map (fun k => (k,combined p k))

/-- 拓扑排序与核验只在构建证书时执行。即使误排也必须覆盖每个节点。
    回到同一声明的选择边没有自动子项。 -/
def certify (p : Program) : Result Table :=
  let sorted := order p
  match p.nodes.find? (fun n => !sorted.contains n.key) with
  | some n => .error ("自动环或未知依赖 " ++ n.key)
  | none => compile (machineSpec p)

theorem certified {p t} (valid : certify p = .ok t) {n : Node} (member : n ∈ p.nodes) :
    t.lookup n.key = some ((combined p n.key).cost t + 1) := by
  simp only [certify] at valid
  split at valid
  · contradiction
  · rename_i done
    have has : n.key ∈ order p := by simpa using List.find?_eq_none.mp done n member
    exact (checked valid (List.mem_map.mpr ⟨n.key,has,rfl⟩)).2

theorem exit_bound {p t} (valid : certify p = .ok t) {n : Node} {f : Frame}
    (member : n ∈ p.nodes) (k : n.key = f.address) (auto : n.offer = .auto)
    {g out} (h : (g,out) ∈ n.effect.exits) :
    (exitShape out).cost t < frameCost t f := by
  rw [frameCost,← k,certified valid member]
  apply Nat.lt_succ_of_le
  apply alternative_bound
  exact List.mem_flatMap.mpr ⟨n,List.mem_filter.mpr ⟨member,by simp [auto]⟩,
    List.mem_map.mpr ⟨(g,out),h,rfl⟩⟩

def cursorRank (t : Table) : Cursor → Nat
  | .finish .. => 0
  | .live w ws => stackCost t (w::ws)

def stateRank (t : Table) (s : State) := cursorRank t s.pc

theorem entered (t : Table) {ws pc} (e : enter ws = .ok pc) :
    cursorRank t pc = stackCost t ws := by
  cases ws with
  | nil => contradiction
  | cons w ws => cases e; rfl

theorem transfer_bound (t : Table) {lib s env tail exit pc}
    (e : Machine.transfer lib s env tail exit = .ok pc) :
    cursorRank t pc ≤ (exitShape exit).cost t + stackCost t tail := by
  cases exit with
  | push b => rw [entered t e,block_push]; exact Nat.le_refl _
  | pop => rw [entered t e,exitShape,Shape.cost,Nat.zero_add]; exact Nat.le_refl _
  | ret test =>
    rw [Machine.transfer] at e
    obtain ⟨_,_,e⟩ := ok_bind e
    obtain ⟨cut,_,e⟩ := ok_bind e
    cases pc with
    | finish => exact Nat.zero_le _
    | live w ws =>
      rw [exitShape,Shape.cost,Nat.zero_add]
      exact Nat.le_of_lt (leave_decreases t cut tail e)
  | endGame winners =>
    rw [Machine.transfer] at e
    obtain ⟨_,_,e⟩ := ok_bind e
    obtain ⟨seats,_,e⟩ := ok_bind e
    cases seats with
    | nil => contradiction
    | cons w ws => cases e; exact Nat.zero_le _

/-- 直接量化实际单步的任意状态，不需要可达性、栈正确或归纳假设。 -/
theorem machine_descent {p t s l u} (valid : certify p = .ok t)
    (e : Machine.step p s l = .ok u) (a : l.mode = .auto) :
    stateRank t u < stateRank t s := by
  obtain ⟨n,resolved,legal,run⟩ := Machine.edge_iff.mp e
  have auto := (Machine.single_mode n legal).symm.trans a
  obtain ⟨f,pc,member,key,kind,_,_⟩ := normalized_auto resolved auto
  obtain ⟨_,_,_,hit,transfer⟩ := exit_used run
  have strict := exit_bound valid member key kind hit
  unfold stateRank
  rw [pc]
  exact Nat.lt_of_le_of_lt (transfer_bound t transfer) (Nat.add_lt_add_right strict _)

/-- 运行段不可能无限全部为自动步。对未认证的图不做这种断言。 -/
theorem no_infinite_machine_auto {p t} (valid : certify p = .ok t)
    (states : Nat → State) (labels : Nat → Label)
    (run : ∀ i, Machine.step p (states i) (labels i) = .ok (states (i+1)))
    (automatic : ∀ i, (labels i).mode = .auto) : False := by
  let r := fun i => stateRank t (states i)
  have bound (i : Nat) : r i + i ≤ r 0 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have h : r (i+1) < r i := machine_descent valid (run i) (automatic i)
      omega
  have h := bound (r 0 + 1)
  omega

end Rule.Space.Cost
