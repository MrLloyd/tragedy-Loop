import Protagonist.ActionCards

namespace Joint.Action
open Rule Rule.Machine Rule.Space Rule.Space.Cost

/-- 对词按从左到右的原坐标下钻。只在下方有行时把该坐标接回；
    多个相同字母仍分占各自的原下标。 -/
def words : Nat → List V → (List V → Bool) → List (List V)
  | 0, _, p => if p [] then [[]] else []
  | k+1, alphabet, p => alphabet.flatMap fun a =>
    (words k alphabet (fun tail => p (a::tail))).map (a::·)

theorem words_eq (k : Nat) (alphabet : List V) (p : List V → Bool) :
    words k alphabet p = (Domain.power k alphabet).enumerate.filter p := by
  simp only [Domain.enumerate]
  induction k generalizing p with
  | zero => simp [words,product,List.filter_cons]
  | succ k ih =>
    simp only [words,List.replicate_succ,product,List.filter_flatMap,List.filter_map,
      Function.comp_def,ih]

/-- 旧标签先扣除。传入的 visited 必须属于同一完整父状态和正规形。 -/
def pending (h : Target) (s : State) (n : Normal) (visited : List Label) : List V → Bool :=
  let x := prepare h s
  let seen := visitedRows n.mode visited
  fun vs => decide (vs ∉ seen) && cardTest x s n vs

/-- 在原域的积内，先查左列牌实例，再以同一个消息限制右列。 -/
def prune (h : Target) (s : State) (n : Normal) (visited : List Label) :
    Domain V → List (List V)
  | .power k alphabet => words k alphabet (pending h s n visited)
  | .cross a b => pairs (prepare h s) s n visited a.enumerate b.enumerate
  | d => d.enumerate.filter (pending h s n visited)

theorem prune_eq (h s n visited) (d : Domain V) :
    prune h s n visited d = d.enumerate.filter (fun vs =>
      decide (Label.mk n.mode vs ∉ visited) && keep h s n vs) := by
  cases d <;> simp only [prune,words_eq,Domain.enumerate,pairs_eq,pending,cardTest_eq,
    fresh_values,keep]

def rows (h : Target) (s : State) (n : Normal) (visited : List Label) : List (List V) :=
  prune h s n visited n.dom

def fastRows (h : Target) (s : State) (n : Normal) (visited : List Label) : List (List V) :=
  match n.dom with
  | .cross a b =>
    (Cards.reduce (Cards.relation h s n) (.cross a b)).filter (pending h s n visited)
  | d => prune h s n visited d

theorem rows_eq (h s n visited) :
    rows h s n visited = n.dom.enumerate.filter (fun vs =>
      decide (Label.mk n.mode vs ∉ visited) && keep h s n vs) :=
  prune_eq _ _ _ _ _

theorem fastRows_eq (h s n visited) :
    fastRows h s n visited = (Cards.reduce (Cards.relation h s n) n.dom).filter
      (fun vs => decide (Label.mk n.mode vs ∉ visited) && keep h s n vs) := by
  unfold fastRows
  cases n.dom <;> simp only [prune_eq,pending,cardTest_eq,fresh_values,keep] <;> rfl

theorem rows_iff {h s n visited vs} :
    vs ∈ rows h s n visited ↔
      vs ∈ n.dom.enumerate ∧ Label.mk n.mode vs ∉ visited ∧ keep h s n vs = true := by
  simp only [rows_eq,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]

theorem fastRows_iff {h s n visited vs} :
    vs ∈ fastRows h s n visited ↔ vs ∈ Cards.reduce (Cards.relation h s n) n.dom ∧
      Label.mk n.mode vs ∉ visited ∧ keep h s n vs = true := by
  simp only [fastRows_eq,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]

/-- 入口桥含原标签形状、真实执行和后续同史全等。 -/
theorem original {h s n l t rest u visited}
    (resolved : normalize Round.program s = .ok (some n))
    (e : step Round.program s l = .ok t)
    (run : replay Round.program t rest = .ok u) (hit : exactView h u = true)
    (fresh : l ∉ visited) : l.values ∈ rows h s n visited := by
  obtain ⟨m,ok,accepts,exec⟩ := edge_iff.mp e
  rw [resolved] at ok
  cases ok
  obtain ⟨vs,legal,rfl⟩ := List.mem_map.mp accepts
  exact rows_iff.mpr ⟨legal,fresh,keep_execute exec (fits_of_replay run hit)⟩

end Joint.Action
