import Protagonist.Observation

/-! 每条已生成历史独立定位最近的正常查询。旧目标按版本从新到旧。
只投影完整日志，不调用正向执行。截断日志构造的临时值不用于续行。 -/
namespace Joint.FrontierCut
open Rule Machine

def matchesAt (h : Target) (s : State) (j : Nat) : Bool :=
  exactView h {s with log := s.log.take j}

private def latest (h : Target) (s : State) : Nat → Option Nat
  | 0 => if matchesAt h s 0 then some 0 else none
  | j+1 => if matchesAt h s (j+1) then some (j+1) else latest h s j

private def locate (s : State) (a : Nat × Target) :=
  (latest a.2 s s.log.length).map (a.1, ·)

/-- 有匹配时取最近正常版本的最后共同整步。none 只表示本前缀尚无切点。 -/
def choose (anchors : List (Nat × Target)) (s : State) : Option (Nat × Nat) :=
  anchors.findSome? (locate s)

def At (h : Target) (s : State) (j : Nat) : Prop :=
  j ≤ s.log.length ∧ matchesAt h s j = true

variable {h : Target} {s : State} {j v : Nat} {as : List (Nat × Target)}

private theorem latest_none (n : Nat) :
    latest h s n = none ↔ ∀ i ≤ n, matchesAt h s i ≠ true := by
  induction n with
  | zero => simp [latest]
  | succ n ih =>
    rw [latest]
    split
    · rename_i ok
      exact ⟨by simp, fun all => False.elim (all _ (Nat.le_refl _) ok)⟩
    · rename_i no
      rw [ih]
      exact ⟨fun all i le => if e : i = n+1 then e ▸ no else all i (by omega),
        fun all i le => all i (by omega)⟩

private theorem latest_some (n : Nat) (r : latest h s n = some j) :
    j ≤ n ∧ matchesAt h s j = true ∧ ∀ i ≤ n, matchesAt h s i = true → i ≤ j := by
  induction n with
  | zero =>
    rw [latest] at r
    split at r
    · cases r; exact ⟨Nat.le_refl _,by assumption,fun _ le _ => le⟩
    contradiction
  | succ n ih =>
    rw [latest] at r
    split at r
    · cases r; exact ⟨Nat.le_refl _,by assumption,fun _ le _ => le⟩
    · rename_i no
      obtain ⟨le,ok,most⟩ := ih r
      refine ⟨by omega,ok,fun i bound hit => most i ?_ hit⟩
      have neq : i ≠ n+1 := by rintro rfl; contradiction
      omega

private theorem absent (a : Nat × Target) :
    locate s a = none ↔ ∀ i, ¬At a.2 s i := by
  simp [locate, latest_none, At]

theorem root_iff :
    choose as s = none ↔ ∀ a ∈ as, ∀ i, ¬At a.2 s i := by
  simp only [choose,List.findSome?_eq_none_iff,absent]

/-- 每个选中点均为真实命中，所有更近版本都无命中，且未截短静默尾。 -/
theorem nearest (sel : choose as s = some (v,j)) :
    ∃ before h after, as = before ++ (v,h) :: after ∧
      (∀ a ∈ before, ∀ i, ¬At a.2 s i) ∧ At h s j ∧ ∀ i, At h s i → i ≤ j := by
  obtain ⟨before,⟨w,h⟩,after,split,here,older⟩ := List.findSome?_eq_some_iff.mp sel
  simp only [locate] at here
  cases e : latest h s s.log.length with
  | none => simp [e] at here
  | some k =>
    simp [e] at here
    obtain ⟨rfl,rfl⟩ := here
    obtain ⟨le,eq,most⟩ := latest_some _ e
    exact ⟨before,h,after,split,fun a ha => (absent _).mp (older a ha),
      ⟨le,eq⟩,fun i hi => most i hi.1 hi.2⟩

/-- 对边界表每一个已证正常起点，只需在任意目标路径上给出共同整步。 -/
theorem recognized (cut : At h s j) (v : Nat) (as : List (Nat × Target)) :
    ∃ k, choose ((v,h)::as) s = some (v,k) ∧ At h s k ∧ j ≤ k := by
  cases e : latest h s s.log.length with
  | none => exact False.elim ((latest_none _).mp e j cut.1 cut.2)
  | some k =>
    obtain ⟨le,hit,most⟩ := latest_some _ e
    exact ⟨k,by simp [choose,List.findSome?,locate,e],⟨le,hit⟩,most j cut.1 cut.2⟩

theorem unchanged (same : exactView h s = true) (v : Nat) (as : List (Nat × Target)) :
    choose ((v,h)::as) s = some (v,s.log.length) := by
  have cut : At h s s.log.length := ⟨Nat.le_refl _,by simpa [matchesAt]⟩
  obtain ⟨k,r,ok,le⟩ := recognized cut v as
  rw [Nat.le_antisymm ok.1 le] at r
  exact r

private theorem logs {a b : State} {ls : List Label}
    (run : replay Round.program a ls = .ok b) :
    ∃ tail, b.log = a.log ++ tail ∧ tail.length = ls.length := by
  induction ls generalizing a with
  | nil => cases run; exact ⟨[],by simp,rfl⟩
  | cons l ls ih =>
    cases edge : step Round.program a l with
    | error _ => simp [replay,edge,Except.bind] at run
    | ok t =>
      obtain ⟨ms,log,_⟩ := Space.Safety.exact_event edge
      simp only [replay,edge,Except.bind] at run
      obtain ⟨tail,eq,len⟩ := ih run
      rw [log,List.append_assoc] at eq
      exact ⟨_,eq,by simp [len]⟩

/-- 逐日志位置判定与同一原路径在第 j 个整步后真实停下等价。
    replay 仅出现在证明，计算 choose 不重放。 -/
theorem at_iff {root : State} {ls : List Label} (first : root.log = [])
    (run : replay Round.program root ls = .ok s) :
    At h s j ↔ j ≤ ls.length ∧ ∃ t,
      replay Round.program root (ls.take j) = .ok t ∧
      replay Round.program t (ls.drop j) = .ok s ∧ exactView h t = true := by
  obtain ⟨tail,eq,len⟩ := logs run
  have endLen : s.log.length = ls.length := by simp [eq,first,len]
  unfold At
  rw [endLen]
  refine and_congr_right fun bound => ?_
  have split := replay_add Round.program root (ls.take j) (ls.drop j)
  rw [List.take_append_drop,run] at split
  cases st : replay Round.program root (ls.take j) with
  | error _ => simp [st,Except.bind] at split
  | ok t =>
    simp only [st,Except.bind] at split
    obtain ⟨_,p,l⟩ := logs st
    have sz : t.log.length = j := by simp [p,first,l,Nat.min_eq_left bound]
    obtain ⟨_,q,_⟩ := logs split.symm
    have pre : s.log.take j = t.log := by rw [q,← sz,List.take_left]
    have view : matchesAt h s j = exactView h t := by
      simp only [matchesAt,exactView,visible,groupsOf,pre]
    rw [view]
    exact ⟨fun ok => ⟨t,rfl,split.symm,ok⟩,by rintro ⟨_,e,_,ok⟩; cases e; exact ok⟩

end Joint.FrontierCut
