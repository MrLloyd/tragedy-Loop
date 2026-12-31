import Protagonist.ModuleBoardAmounts

/-! 把正式 G10 规则中的有效版图密换成 F4 已交付盘面的同一数。
    绝望与希望按原实位各求总和，只在最后相减，覆盖所有虚位选择。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 23000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}
  {q : Query} {root t : State} {cap i : Nat}

def tally (p : Panel) (xs : List String) (k : String) :=
  (xs.map (p.count · k)).sum

theorem tile_at (p : Panel) {z : String} (inside : z ∈ boardNames) :
    (tileCounts p).foldl (sumBase z) 0 = p.count z "密" := by
  simp [boardNames] at inside
  rcases inside with rfl|rfl|rfl|rfl <;>
    simp [tileCounts,boardNames,sumBase]

theorem actual_totals {xs : List Death.Coord} (actual : ActualLocations p xs)
    (z : String) (ys : List String) (present : ∀ a ∈ ys, a ∈ p.living) (n : Nat × Nat) :
    (corrections p ys).foldl (accumulate xs z) n =
      (n.1 + tally p (ys.filter (p.zone · == z)) "绝",n.2 + tally p (ys.filter (p.zone · == z)) "希") := by
  induction ys generalizing n with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih (fun a m => present a (List.mem_cons_of_mem _ m))
    have seen := present y List.mem_cons_self
    rw [corrections,List.map_cons,List.foldl_cons]
    unfold corrections at tail
    rw [tail,accumulate]
    simp only [actual y z,seen,true_and]
    by_cases here : p.zone y = z
    · simp [here,List.filter_cons,tally,Nat.add_assoc]
    · simp [here,List.filter_cons]

def data (p : Panel) (rule : String) (xs ov : List Death.Coord) (ys : List String) : Death.Plan :=
  ⟨xs,ov,tileCounts p,rule == "LL.R2",corrections p ys⟩

theorem plot_value {xs ys} (rule : String) (actual : ActualLocations p xs)
    (perm : ys.Perm p.living) (ov : List Death.Coord) {z : String} (inside : z ∈ boardNames) :
    (data p rule xs ov ys).effective z = p.areaPlot rule z := by
  have eq := actual_totals actual z ys (fun _ m => perm.subset m) (0,0)
  have same (k) : tally p (ys.filter (p.zone · == z)) k = tally p (p.atZone z) k :=
    sum_perm ((perm.filter _).map _)
  simp only [Death.Plan.effective,data,Death.Plan.base,Death.Plan.correction,eq,
    tile_at p inside,same,Nat.zero_add,Panel.areaPlot]
  rfl

end Joint.ModuleSupport.Real
