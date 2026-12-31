import Protagonist.ModuleUsePayment
import Protagonist.ModulePlacedUpdate

/-! 203 提交后的所有角色实物逐格等于前账加同一次声明的唯一可能请求。
    对临时工？本人，只有目标为自己时实友恰增加二。 -/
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


open Rule.Ledger Joint.ModuleSupport.Origin Joint.ModuleSupport.Real
variable {key : Key} {z later ps : V} {j : Lean.Json}

theorem pool_read {b : Ledger.Pool} {keys : List Cell}
    (known : Ledger.Support b keys) (a : Cell) :
    Ledger.measure a (b.post keys) = b.visible a := by
  by_cases yes : a ∈ (b.post keys).map Prod.fst
  · obtain ⟨⟨c,n⟩,h,e⟩ := List.mem_map.mp yes
    change c = a at e
    subst c
    exact (measure_of_mem (known.unique.sublist (projected_subset b keys)) h).trans (positive_row h).2.2
  rw [Ledger.absent yes]
  by_cases mem : a ∈ keys
  · apply Decidable.byContradiction
    intro ne
    refine yes (List.mem_map.mpr ⟨(a,b.visible a),List.mem_flatMap.mpr ⟨a,mem,?_⟩,rfl⟩)
    rw [Ledger.Pool.atCell,if_pos (Nat.pos_of_ne_zero (Ne.symm ne))]
    exact List.mem_cons_self ..
  have never : a ∉ b.affected := fun h => mem ((known.same a).mpr h)
  simp only [Ledger.Pool.affected,List.map_append,List.mem_append,not_or] at never
  have e : b.proposed a = 0 := by
    rw [Ledger.Pool.proposed,net,Ledger.absent never.1,Ledger.absent never.2,Nat.zero_sub,Nat.zero_add]
  simp [Ledger.Pool.visible,e]

theorem patch_203 (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 203) {k x}
    (both : ∀ row ∈ [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1],
      Agree.containsWrite row.effect.patch k x = true) :
    (k,x) ∈ n.node.effect.patch := by
  have only : Round.program.nodes.filter (·.point == 203) =
      [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] := rfl
  apply Agree.containsWrite_mem
  apply both
  rw [←only]
  exact List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩

def Dues (p q : Panel) (key : Key) :=
  ∃ xs, Payment key xs ∧ ∀ b ∈ Deal.characterNames, ∀ token,
    q.count b token = p.count b token + Ledger.measure (b,token) xs

theorem submitted_at
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 203)
    (run : execute Round.program s n l = .ok t)
    (stamp : Stamped (Source.view mid) key z later ps) (yes : key ∈ reporters)
    {p q : Panel} (left : Delta.Supplies s.now p) (right : Delta.Supplies t.now q) :
    s.now.lookup "moves" = some (.many .seq Deal.locT []) ∧ Dues p q key := by
  obtain ⟨pc,rfl⟩ := at_203 init pre norm h point
  obtain ⟨moves,old,plus,pool,_,paid⟩ := requests_at init pre pc stamp yes
  obtain ⟨_,result,written⟩ := Delta.patch_at h run
    (patch_203 (k:="tokens") (x:=expr "G3.收支") h point (by decide +kernel))
  rw [Rule.Progress.unit_call (body:=Stock.balances) ⟨_,_,rfl,rfl,rfl⟩] at result
  obtain ⟨ks,support,same⟩ := balance_exact pool _ _
  cases Except.ok.inj (same.symm.trans result)
  have read := (read_field pool).1
  refine ⟨moves,plus,paid,?_⟩
  intro a mem kind
  have off : a ∉ Deal.boardNames := (by decide : ∀ a ∈ Deal.characterNames, a ∉ Deal.boardNames) a mem
  rw [right.count _ _ _ written,left.count _ _ _ read,pool_read support,Ledger.Pool.visible]
  simp only [off,if_false,Ledger.Pool.proposed,net,show ∀ a, Ledger.measure a [] = 0 from fun a => rfl,
    Nat.sub_zero]

theorem Dues.change {p q : Panel} (due : Dues p q key) :
    (∀ a ∈ Deal.characterNames, ∀ k, q.count a k = p.count a k) ∨
      key = ("临时工？",1) ∧ ∃ b ∈ Deal.characterNames,
        q.count b "友" = p.count b "友" + 2 ∧
        ∀ a ∈ Deal.characterNames, ∀ k, (a,k) ≠ (b,"友") → q.count a k = p.count a k := by
  obtain ⟨xs,valid,eq⟩ := due
  rcases valid with rfl|⟨rfl,b,mem,rfl⟩
  · exact .inl (fun a h k => eq a h k)
  right
  refine ⟨rfl,b,mem,?_,?_⟩
  · rw [eq b mem];simp [Ledger.measure]
  intro a h k other
  rw [eq a h];simp [Ledger.measure,Ne.symm other]

end Joint.ModuleSupport.Notice.Use
