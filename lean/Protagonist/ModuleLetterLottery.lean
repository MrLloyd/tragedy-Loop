import Protagonist.ModuleLetterEligible

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

/-- 正向用席查字母，反向用字母序号还原席。只枚举三种开关，
    不对剧本、轮次、消息长度或筹数设置上界。 -/
def switches (x : List String) :=
  (x.contains "LL.R10",x.contains "LL.R11",x.contains "LL.R8")

def chooseRule (m : Bool × Bool × Bool) (k : String) :=
  if k == "A" then m.1 else if k == "B" then m.2.1 else m.2.2

theorem mask (x : List String) : ruleOff x = chooseRule (switches x) := by
  funext k
  simp only [ruleOff,chooseRule,switches]
  split <;> first | rfl | split <;> rfl

def seatsAfter (f : String → Bool) (xs : List String) (stop : Bool) :=
  let out := if stop then [] else (index.filter (fun z => f (idOf xs z))).map Prod.fst
  ["0","1","2"].filter (! out.contains ·)

def ordinary (f : String → Bool) (xs : List String) :=
  xs.zipIdx.filterMap (fun (k,i) => if f k then none else some (toString i))

def rulesAgree (f : String → Bool) (xs : List String) :=
  seatsAfter f xs false == ordinary f xs &&
  index.any (atC xs (seatsAfter f xs false)) == f "C" &&
  index.any (atC xs (seatsAfter f xs true)) == false

theorem all_masks (a b c : Bool) :
    (Finale.orders.map Prod.snd).all (rulesAgree (chooseRule (a,b,c))) = true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem agree (x : List String) {xs} (order : xs ∈ Finale.orders.map Prod.snd) :
    qualified x xs false = ordinary (ruleOff x) xs ∧
    index.any (atC xs (qualified x xs false)) = ruleOff x "C" ∧
    index.any (atC xs (qualified x xs true)) = false := by
  have m := List.all_eq_true.mp (all_masks (switches x).1 (switches x).2.1 (switches x).2.2) xs order
  rw [show ((switches x).1,(switches x).2.1,(switches x).2.2) = switches x from rfl,← mask] at m
  simp only [rulesAgree,Bool.and_eq_true,beq_iff_eq] at m
  exact ⟨m.1.1,m.1.2,m.2⟩

def forLetter (xs : List String) (k : String) :=
  (index.filter fun z => idOf xs z == k).map Prod.fst

def notice (xs : List String) (k : String) (w : List String) :=
  xs.zipIdx.any fun (a,i) => a == k && w == [toString i]

def atLock (x xs : List String) (stop : Bool) (k : String) :=
  (index.filter (fun z => idOf xs z == k && (excluded x xs stop).contains z.1)).map Prod.fst

theorem unique_key {xs} (order : xs ∈ Finale.orders.map Prod.snd) {k : String}
    (which : k = "A" ∨ k = "B") :
    notice xs k (forLetter xs k) = true ∧ (forLetter xs k).isEmpty = false := by
  have ok (key : String) (same : key = "A" ∨ key = "B") :
      (Finale.orders.map Prod.snd).all (fun row =>
        notice row key (forLetter row key) && !(forLetter row key).isEmpty) = true := by
    rcases same with rfl|rfl <;> decide +kernel
  simpa using List.all_eq_true.mp (ok k which) _ order

theorem in_lock (x xs : List String) (stop : Bool) (k : String) :
    atLock x xs stop k =
      if ruleOff x k && !stop then forLetter xs k else [] := by
  have contains (z : Index) (m : z ∈ index) :
      (excluded x xs stop).contains z.1 = (ruleOff x (idOf xs z) && !stop) := by
    cases stop
    · simp only [excluded,Bool.false_eq_true,if_false,Bool.not_false,Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem,List.mem_map]
      constructor
      · rintro ⟨⟨a,i⟩,yes,eq⟩
        obtain ⟨entry,hit⟩ := List.mem_filter.mp yes
        have iz := index_unique (p:=z.1) (i:=i) (j:=z.2) (by rw [← eq];exact entry) m
        change ruleOff x (xs[i]?.getD "") = true at hit
        rw [iz] at hit;exact hit
      · exact fun yes => ⟨z,List.mem_filter.mpr ⟨m,yes⟩,rfl⟩
    · simp [excluded]
  rw [atLock,forLetter]
  have reduction : index.filter (fun z => idOf xs z == k && (excluded x xs stop).contains z.1) =
      index.filter (fun z => idOf xs z == k && (ruleOff x k && !stop)) := by
    apply List.filter_congr
    intro z m
    rw [contains z m]
    by_cases h : idOf xs z = k <;> simp [h,beq_eq_false_iff_ne.mpr]
  rw [reduction]
  cases test : (ruleOff x k && !stop) <;> simp

end Joint.ModuleSupport.Letters
