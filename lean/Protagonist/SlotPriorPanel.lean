import Protagonist.SlotPrior
import Protagonist.PlotActual
import Protagonist.ModulePlacedKeys

/-! 编址前的旧列与正式 F4 同步。初态阶段空串与开局均不触发第五阶段。
    地点只需真实活卡触发的方向，移除区等额外旧值不能删去同区见证。 -/
namespace Joint.SlotPrior
open Support Rule Rule.Machine Rule.Deal Rule.Ledger Rule.Space.Safety
  ModuleSupport.Delta ModuleSupport.Origin
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {r t : Row} {xs ys : Grid} {ks : List Coord} {old : Seen}

def events (s : Seen) (rows : List Coord) : List Gain :=
  if s.phase != "5" then [] else rows.filterMap fun row =>
    match row with
    | ["实物",z,"密","=",n] =>
      if Make.boards.contains z && n.toNat?.isSome then
        some (Gain.mk s.cycle z ((s.live.filter (·.2 == z)).map Prod.fst))
      else none
    | _ => none

def install (s : Seen) (rows : List Coord) : Seen :=
  { rows.foldl update s with gains := s.gains ++ events s rows }

theorem apply_rows (s : Seen) (args : List String) :
    consume s ("盘面",args) = install s (panelRows args) := rfl

theorem branches (s : Seen) (row : Coord) (P : Coord → Seen → Prop)
    (round : ∀ n, P ["轮","=",n] {s with cycle := n})
    (step : ∀ k, P ["阶段","=",k] {s with phase := k})
    (up : ∀ a z, P ["角色",a,"=",z,"活"] {s with live := (a,z)::(s.live.filter (·.1 != a))})
    (down : ∀ a tail, P ("角色"::a::"="::tail) {s with live := s.live.filter (·.1 != a)})
    (skip : ∀ x, P x s) : P row (update s row) := by
  unfold update
  split
  · exact round _
  · exact step _
  · dsimp only
    split
    · exact up _ _
    · exact down _ _
  · exact skip _

theorem untouched (s : Seen) (row : Coord) :
    (row.head? ≠ some "轮" → (update s row).cycle = s.cycle) ∧
    (row.head? ≠ some "阶段" → (update s row).phase = s.phase) ∧
    (∀ a z, row.take 2 ≠ ["角色",a] → s.live.lookup a = some z →
      (update s row).live.lookup a = some z) := by
  refine branches s row (fun r t =>
    (r.head? ≠ some "轮" → t.cycle = s.cycle) ∧
    (r.head? ≠ some "阶段" → t.phase = s.phase) ∧
    (∀ a z, r.take 2 ≠ ["角色",a] → s.live.lookup a = some z → t.live.lookup a = some z)) ?_ ?_ ?_ ?_ ?_
  all_goals intros; refine ⟨?_,?_,?_⟩
  all_goals first | exact fun _ => rfl | exact fun h => (h rfl).elim | exact fun _ _ _ e => e | skip
  all_goals
    rename_i b ext
    intro a z apart prev
    have ne : a ≠ b := fun h => apart (by rw [h];rfl)
    simp only [List.lookup_cons,show (a == b) = false by simp [ne],Plot.filter_same _ ne]
    exact prev

theorem update_live {a z : String} {rows : List Coord}
    (good : ∀ x ∈ rows, x.take 2 = ["角色",a] → x = ["角色",a,"=",z,"活"])
    (prior : old.live.lookup a = some z ∨ ["角色",a,"=",z,"活"] ∈ rows) :
    (rows.foldl update old).live.lookup a = some z := by
  induction rows generalizing old with
  | nil => exact prior.resolve_right (by simp)
  | cons x xs ih =>
    have report : (update old ["角色",a,"=",z,"活"]).live.lookup a = some z := by
      change ((a,z)::(old.live.filter (·.1 != a))).lookup a = _
      simp [List.lookup_cons]
    rw [List.foldl_cons]
    apply ih (fun r h => good r (List.mem_cons_of_mem _ h))
    rcases prior with before|seen
    · left
      by_cases same : x.take 2 = ["角色",a]
      · rw [good _ (List.mem_cons_self ..) same]; exact report
      · exact (untouched _ _).2.2 a z same before
    · rcases List.mem_cons.mp seen with rfl|tail
      · exact .inl report
      · exact .inr tail

structure Accurate (r : Row) (s : Seen) : Prop where
  clock : ∀ c d p, Time r c d p → s.cycle = toString c ∧ (s.phase == "5") = (p == "5")
  live : ∀ a z, Plot.ShownAt r a z → V.key "卡" a ∉ Invariant.items r "dead" →
      s.live.lookup a = some z

theorem Accurate.rows (before : Accurate r old) (left : Plot.GridAt r xs) (right : Plot.GridAt t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (valid : Covers Round.program.schema r) :
    Accurate t (install old (changedRows xs ys ks)) := by
  constructor
  · intro c d p now
    obtain ⟨b,e,q,thenTime⟩ := covers_time valid
    have first := left.time thenTime
    have last := right.time now
    have held := before.clock _ _ _ thenTime
    refine ⟨single_sync keys first.cycle last.cycle (by decide) (by decide) update Seen.cycle id
      (fun s r => (untouched s r).1) (fun _ => rfl) old held.1,?_⟩
    exact single_sync keys first.phase last.phase (by decide) (by decide)
      update (fun s => s.phase == "5") (· == "5") (fun s r diff => congrArg (· == "5") ((untouched s r).2.1 diff))
      (fun _ => rfl) old held.2
  · intro a z shown alive
    have present := (right.live a z).mpr ⟨shown,alive⟩
    apply update_live (old:=old) (rows := changedRows xs ys ks)
    · intro x seen key
      rw [Plot.same_row keys (key:=["角色",a]) (tag:="角色") rfl (by decide) (by decide)
        left.person right.person seen key,report,present]
      rfl
    · by_cases eq : value xs ["角色",a] = value ys ["角色",a]
      · obtain ⟨whereAt,aliveAt⟩ := (left.live a z).mp (eq.trans present)
        exact Or.inl (before.live _ _ whereAt aliveAt)
      · have m := Plot.changed_key keys eq
        rw [report,Plot.canonical_head (tag:="角色") rfl (by decide),present] at m
        exact Or.inr m

end Joint.SlotPrior
