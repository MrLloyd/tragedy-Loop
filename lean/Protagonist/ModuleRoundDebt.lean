import Protagonist.ModuleRoundImpact

/-! 到期标记的控制弧。考察将要消费该标记的轮号，分流进新轮时该轮号
    不变，复原时清空；其余可能置真的唯一写点是 311。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Origin.Track

def finalKeys := ["决战准备","答题","判定","整组推理"]
def register (s : State) (k : String) := if k ∈ startKeys then loopN s else loopN s + 1
def earns (n : Node) := n.point == 311 && !startKeys.contains n.key &&
  Rule.Source.has n "dueGrant" (either (f "dueGrant") (Event.any 13)) &&
  Rule.Source.prior n "dueGrant" && Rule.Source.prior n "eventBatch"
def consume (n : Node) := n.key == "复原" && Rule.Source.has n "dueGrant" (expr "G6.清到期")
def moves (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => finalKeys.contains k || (!finalKeys.contains n.key &&
    (consume n || (((startKeys.contains k == startKeys.contains n.key && stableField n "loop") ||
      (n.key == "分流" && ["商议","手下初区"].contains k && n.point == 83 &&
        singleWrite n "loop" nextLoop)) && (stableField n "dueGrant" || earns n))))
  | _ => true

theorem checked_debt : program.nodes.all fun n => n.effect.exits.all fun q =>
    moves n (target q.2) := by decide +kernel

variable {guard : E} {out : Machine.Exit} {k : String}
theorem transfer (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (leg : Transit s t l n env guard out)
    (pc : t.pc = pcAt k) (openKey : k ∉ finalKeys) :
    n.node.key ∉ finalKeys ∧ ((n.node.key = "复原" ∧ t.now.lookup "dueGrant" = some (.b false)) ∨
      (register s n.node.key = register t k ∧
      (stableField n.node "dueGrant" = true ∨ earns n.node = true))) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked_debt _ leg.mem) (guard,out) leg.entry
  rw [leg.jump pc] at ok
  simp only [moves,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    List.contains_iff_mem,openKey,false_or,beq_iff_eq] at ok
  refine ⟨fun m => ok.1 (List.contains_iff_mem.mpr m),?_⟩
  have full := (Invariant.reachable_layout init prev).1
  rcases ok.2 with used|⟨arc,keep⟩
  · obtain ⟨_,_,_,_,read,held⟩ := Rule.Source.committed full leg.mem leg.run leg.bound
      (Bool.and_eq_true_iff.mp used).2
    have link : Linked program.library "G6.清到期" "_单位" (.b false) := ⟨_,_,rfl,rfl,rfl⟩
    rw [unit_call link,E.b,eval.eq_1] at read
    cases read
    exact .inl ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp used).1,held⟩
  refine .inr ⟨?_,keep⟩
  rcases arc with ⟨flag,stable⟩|⟨⟨⟨branch,dest⟩,point⟩,push⟩
  · have eq : loopN t = loopN s := by simp only [loopN,Invariant.nat,leg.unchanged stable]
    have same : k ∈ startKeys ↔ n.node.key ∈ startKeys := by
      rw [←List.contains_iff_mem,←List.contains_iff_mem,flag]
    rw [register,register,eq];simp [same]
  · have dest' : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
      rcases dest with rfl|rfl <;> simp [pc]
    have target : k ∈ startKeys := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
      rcases dest with rfl|rfl <;> decide
    have advance := (leg.loop_advance full).2.2 (leg.pc.trans (congrArg pcAt branch)) dest'
    rw [register,register,branch,if_pos target,if_neg (by decide : "分流" ∉ startKeys)]
    obtain ⟨_,read,held⟩ := leg.write push
    have avail : grant program.schema 83 .now "loop" = some .nat := by decide +kernel
    have now := (window avail).trans (read_nat full avail)
    rw [point] at read
    rcases or_cond read with ⟨_,up⟩|⟨_,same⟩
    · rw [read_inc time_links.1 now] at up
      cases up
      simp only [loopN,Invariant.nat,held]
    · rw [field_now now] at same
      cases same
      have eq : loopN t = loopN s := by simp only [loopN,Invariant.nat,held]
      omega


theorem earned_at (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (leg : Transit s t l n env guard out) (bonus : earns n.node = true) :
    ∃ earlier now, s.now.lookup "dueGrant" = some (.b earlier) ∧
       t.now.lookup "dueGrant" = some (.b (earlier || now)) ∧
       (∀ bit, Batch (Column bit) s.now →
         now = (!(Invariant.items s.now "eventBatch").isEmpty && bit)) := by
  simp only [earns,Bool.and_eq_true] at bonus
  have full := (Invariant.reachable_layout init prev).1
  obtain ⟨mid,_,val,data,read,post⟩ :=
    Rule.Source.committed full leg.mem leg.run leg.bound bonus.1.1.2
  obtain ⟨_,old,ty⟩ := full.1 "dueGrant" _ rfl
  obtain ⟨earlier,rfl⟩ := typed_bit ty
  have flag : (Rule.Source.view mid).now.lookup "dueGrant" = some (.b earlier) :=
    (visible_lookup (show grant program.schema 310 .now "dueGrant" = some .bit by decide +kernel) _).trans
      ((data.priorField _ bonus.1.2).trans old)
  have seen : (Rule.Source.view mid).now.lookup "eventBatch" = s.now.lookup "eventBatch" :=
    (visible_lookup (show grant program.schema 310 .now "eventBatch" = some (seqT Event.impactT)
      by decide +kernel) _).trans (data.priorField _ bonus.2)
  cases earlier with
  | true =>
    rw [either,Rule.Death.eval_cond (field_now flag),if_pos rfl,E.b,eval.eq_1] at read
    cases read
    by_cases one : Batch (Column true) s.now
    · refine ⟨true,!(Invariant.items s.now "eventBatch").isEmpty,old,post,?_⟩
      intro bit batch
      have same := (batch_value (lib := program.library) (env := env) full.1 seen one).symm.trans
        (batch_value full.1 seen batch)
      simpa using V.b.inj (Except.ok.inj same)
    · refine ⟨true,false,old,post,?_⟩
      rintro (_|_) batch
      · simp
      · exact False.elim (one batch)
  | false =>
    rw [either,Rule.Death.eval_cond (field_now flag),if_neg (by decide : false ≠ true)] at read
    obtain ⟨_,new,ty⟩ := (Invariant.reachable_layout init (.extend prev leg.raw)).1.1 "dueGrant" _ rfl
    obtain ⟨b,rfl⟩ := typed_bit ty
    cases Option.some.inj (post.symm.trans new)
    refine ⟨false,b,old,by simpa,?_⟩
    intro bit batch
    exact V.b.inj (Except.ok.inj (read.symm.trans (batch_value full.1 seen batch)))

end Joint.ModuleSupport.Delta.StartRound
