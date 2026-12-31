import Protagonist.PlotOrigins

/-! 从原步的严格实物增加推出同格有加列。用 G3 的实物收支与护余公式，
    允许饱和、重复输入、先扣后加和其他格的变化。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Ledger Rule.Event.Evidence
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def Rises (s t : State) (z : String) :=
  ∃ old now, s.now.lookup "tokens" = some (cells old) ∧ t.now.lookup "tokens" = some (cells now) ∧
    measure (z,"密") old < measure (z,"密") now

theorem Rises.lt {s t z old now} (h : Rises s t z)
    (before : s.now.lookup "tokens" = some (cells old))
    (after : t.now.lookup "tokens" = some (cells now)) :
    measure (z,"密") old < measure (z,"密") now := by
  obtain ⟨xs,ys,a,b,c⟩ := h
  rw [before] at a
  rw [after] at b
  rw [injective.mp (Option.some.inj a),injective.mp (Option.some.inj b)]
  exact c

theorem Rises.nonempty {s t z} (h : Rises s t z) (no : t.now.lookup "tokens" = some (cells [])) :
    False := by
  obtain ⟨_,_,a,b,c⟩ := h
  rw [no] at b
  cases injective.mp (Option.some.inj b)
  exact Nat.not_lt_zero _ c

theorem lesser (q : Cell) (spent : List V) (xs : List Count) :
    measure q (xs.flatMap (less spent)) ≤ measure q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,Rule.Ledger.append,less]
    have eq : measure q (x::xs) = (if x.1 = q then x.2 else 0) + measure q xs := rfl
    rw [eq]
    refine Nat.add_le_add ?_ ih
    split
    · rw [Rule.Ledger.measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      split <;> first | exact remaining_le .. | exact Nat.le_refl _
    · exact Nat.zero_le _

theorem post_bound (q : Cell) (b : Pool) (xs : List Cell) (unique : xs.Nodup) :
    measure q (b.post xs) ≤ b.proposed q := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [Pool.post,List.flatMap_cons,Rule.Ledger.append]
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp unique
    by_cases same : q = x
    · subst x
      have tail := Rule.Ledger.absent (show q ∉ (b.post xs).map Prod.fst from
        fun h => absent ((projected_subset b xs).subset h))
      rw [show xs.flatMap b.atCell = b.post xs from rfl,tail,Nat.add_zero,Pool.atCell]
      split
      · simp only [Rule.Ledger.measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_true,Nat.add_zero]
        unfold Pool.visible
        split
        · split
          · exact Nat.min_le_left ..
          · exact Nat.zero_le _
        · exact Nat.le_refl _
      · exact Nat.zero_le _
    · have zero : measure q (b.atCell x) = 0 := by
        unfold Pool.atCell
        split <;> simp [Rule.Ledger.measure,Ne.symm same]
      rw [zero,Nat.zero_add]
      exact ih unique

theorem Rises.in_adds {s t z} {b : Pool} {xs : List Cell} (h : Rises s t z) (unique : xs.Nodup)
    (old : s.now.lookup "tokens" = some (cells b.old))
    (now : t.now.lookup "tokens" = some (cells (b.post xs))) : Adds z (cells b.plus) := by
  have lt := Nat.lt_of_lt_of_le (h.lt old now) (post_bound _ _ _ unique)
  have present : (z,"密") ∈ b.plus.map Prod.fst := by
    apply Classical.byContradiction
    intro miss
    rw [Pool.proposed,net,absent miss,Nat.add_zero] at lt
    exact Nat.not_lt_of_le (Nat.sub_le ..) lt
  obtain ⟨⟨q,n⟩,inside,eq⟩ := List.mem_map.mp present
  change q = _ at eq
  subst q
  exact ⟨n,_,_,_,rfl,List.mem_map_of_mem inside⟩

theorem Rises.not_paid {s t z lib env mid b v} (h : Rises s t z)
    (seen : Reads mid b) (held : s.now.lookup "tokens" = some (cells b.old))
    (look : t.now.lookup "tokens" = some v)
    (paid : eval lib mid env Death.minusGuards = .ok v) : False := by
  obtain ⟨spent,rfl⟩ := Rule.Ledger.charged seen.old paid
  exact Nat.not_lt_of_le (lesser _ _ _) (h.lt held look)

def AddedAt (s t : State) (n : Node) (env : Row) (z : String) :=
  settlement n = true ∧ ∃ mid ids prep plus, Rule.Source.Layer s t n env mid ids prep ∧
    mid.now.lookup "adds" = some plus ∧ Adds z plus

theorem Rises.at_write {s t l n env g out z}
    (h : Rises s t z) (e : Rule.Progress.Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) :
    AddedAt s t n.node (env ++ n.env) z := by
  have valid := List.all_eq_true.mp tokenShapes _ e.mem
  simp only [tokenShape,Bool.and_eq_true,Bool.or_eq_true] at valid
  rcases valid with ⟨w,after⟩ | ⟨⟨_,pre⟩,writers⟩
  · obtain ⟨_,_,a,look⟩ := pre_lookup e.run (Agree.containsWrite_mem w) (by simpa using after)
    obtain ⟨_,_,value⟩ := Event.Bound.call_result clear_link a
    change eval _ _ _ Stock.noCounts = _ at value
    rw [Stock.noCounts,E.empty,eval.eq_1] at value
    cases value
    exact False.elim (h.nonempty look)
  rcases writers with ((fixed|zero)|debit)|sale
  · have same := same_field e.run fixed
    obtain ⟨old,_,held,_⟩ := id h
    exact False.elim (Nat.lt_irrefl _ (h.lt held (same.trans held)))
  · obtain ⟨_,_,_,_,a,look⟩ := Rule.Source.committed full e.mem e.run e.bound zero
    obtain ⟨_,_,value⟩ := Event.Bound.call_result clear_link a
    change eval _ _ _ Stock.noCounts = _ at value
    rw [Stock.noCounts,E.empty,eval.eq_1] at value
    cases value
    exact False.elim (h.nonempty look)
  · obtain ⟨mid,_,_,d⟩ := Rule.Source.layer full e.mem e.run e.bound (Agree.containsWrite_mem debit)
    obtain ⟨_,seen,old⟩ := frozen_stock full d pre
    obtain ⟨_,a,look⟩ := d.after _ _ (Agree.containsWrite_mem debit)
    obtain ⟨_,_,value⟩ := Event.Bound.call_result ward_link a
    exact False.elim (h.not_paid seen old look value)
  · refine ⟨sale,?_⟩
    have write : ∃ q, (q = receipt ∨ q = Rule.Ledger.optional) ∧ ("tokens",q) ∈ n.node.effect.patch := by
      rcases Bool.or_eq_true_iff.mp sale with a|a
      · exact ⟨_,.inl rfl,Agree.containsWrite_mem a⟩
      · exact ⟨_,.inr rfl,Agree.containsWrite_mem a⟩
    obtain ⟨q,kind,w⟩ := write
    obtain ⟨mid,ids,prep,d⟩ := Rule.Source.layer full e.mem e.run e.bound w
    obtain ⟨b,seen,old⟩ := frozen_stock full d pre
    obtain ⟨v,a,look⟩ := d.after _ _ w
    have paths : eval Round.program.library (Rule.Source.view mid) (env ++ n.env) receipt = .ok v ∨
        eval Round.program.library (Rule.Source.view mid) (env ++ n.env) paid = .ok v := by
      rcases kind with rfl|rfl
      · exact .inl a
      · exact Event.Bound.cond_result a
    rcases paths with paidOut|spent
    · obtain ⟨arg,_,value⟩ := Event.Bound.call_result bill_link paidOut
      obtain ⟨xs,keys,eq⟩ := balance_exact seen (suffix Round.program.library bill.key) [(bill.arg,arg)]
      change eval _ _ _ Stock.balances = _ at value
      rw [eq] at value
      cases value
      have add := seen.plus
      rw [Rule.Source.view,restrict,visible_lookup tokenAccess.2.1] at add
      exact ⟨mid,ids,prep,_,d,add,h.in_adds keys.unique old look⟩
    · obtain ⟨_,_,value⟩ := Event.Bound.call_result ward_link spent
      exact False.elim (h.not_paid seen old look value)

theorem Rises.pending {s t l n env g out z}
    (h : Rises s t z) (e : Rule.Progress.Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "任意提交") :
    ∃ plus, s.now.lookup "adds" = some plus ∧ Adds z plus := by
  have atCommit := Rule.Progress.same_pc (e.pc.symm.trans pc)
  have stable : Round.program.nodes.all (fun n =>
      n.key != "任意提交" || Rule.Source.prior n "adds") = true := by decide +kernel
  have pre := List.all_eq_true.mp stable _ e.mem
  simp only [atCommit,bne_self_eq_false,Bool.false_or] at pre
  obtain ⟨_,_,_,_,plus,layer,raw,atSite⟩ := h.at_write e full
  exact ⟨plus,(layer.priorField _ pre).symm.trans raw,atSite⟩

/-- 同一真实提交的一次盘差。其余步骤和盘面同步另由逐点读写判定。 -/
theorem Rises.source {c first s t l seat p g}
    (rise : Rises s t g.area)
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (edge : step Round.program s l = .ok t)
    (pc : s.pc = pcAt "任意提交") (fs : FSSelection s.now)
    (day : s.now.lookup "day" = some (.n g.prior.day))
    (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (cycle : g.prior.cycle = Rule.Progress.loopN s)
    (sites : VisibleSites p g.prior s.now)
    (roles : ∀ u, Reach Round.program first u → u.pc = pcAt "五任意" →
      AssignmentAt p (Rule.Progress.view 0 u))
    (delta : extract (visible t seat) = extract (visible s seat) ++ [g]) :
    StepSource p seat s t := by
  have inside : g ∈ extract (visible t seat) := by rw [delta]; simp
  have ok : g.area ∈ boardNames := by
    have eq : Make.boards = boardNames := by decide
    rw [← eq]
    exact (strict inside).2.2.1
  obtain ⟨_,_,_,_,tr⟩ := Rule.Progress.transit verified init reach edge
  obtain ⟨_,read,credit⟩ := rise.pending tr (Invariant.reachable_layout init reach).1 pc
  obtain ⟨k,mark,auth⟩ := pending_authorized verified init reach pc fs day phase ok read credit sites roles
  exact Or.inr ⟨g,k,delta,cycle,pc,mark,auth⟩

end Joint.Plot
