import Protagonist.StepTraversal
import Protagonist.IntervalProof

/-! 一份原写法的一棵持久前缀树。done 保存已结清节点，todo 保存尚可续算的节点。
    快速域以外的行只在完整轮补算。 -/
namespace Joint.Frontier
open Rule Machine

structure Visit where
  normal : Normal
  visited : List Label
  tried : Option Target
  parked : Bool

structure Leaf where
  state : State
  progress : Option Visit := none

def Leaf.rest (x : Leaf) := x.progress.map fun v => (v.normal,v.visited)
def Leaf.tried (x : Leaf) := x.progress.bind Visit.tried
def Leaf.parked (x : Leaf) := x.progress.any Visit.parked
def Leaf.refresh (x : Leaf) := {x with progress := x.progress.map fun (v : Visit) => {v with tried := none}}

@[simp] theorem Leaf.rest_refresh (x : Leaf) : x.refresh.rest = x.rest := by
  simp [rest,refresh,Function.comp_def]

structure Deck where
  todo : List Leaf := []
  settled : List (State × Option Normal) := []
  failed : Bool := false

def newLeaf (s : State) : Leaf := {state := s}
def Deck.seed (s : State) : Deck := {todo := [newLeaf s]}
def Deck.states (a : Deck) := a.todo.map Leaf.state ++ a.settled.map Prod.fst

/-- 清空快速已筛标记的对照操作。实际续票仅在同一叶、同一目标且快速模式下复用，
    证书见 Good.marked。完整模式和不同目标总从未删原域重检。 -/
def Deck.refresh (a : Deck) : Deck :=
  {a with todo := a.todo.map Leaf.refresh}

@[simp] theorem Deck.refresh_states (a : Deck) : a.refresh.states = a.states := by
  simp [refresh,states,Function.comp_def,Leaf.refresh]

/-- 完整轮暂缓只留恢复记录，父停点在旧结清位置输出一次。 -/
def Deck.ordered (a : Deck) :=
  let done := a.settled.map Prod.fst
  (a.todo.filter fun x => !(x.parked && done.contains x.state)).map Leaf.state ++ done

@[simp] theorem Deck.mem_ordered (a : Deck) (s : State) :
    s ∈ a.ordered ↔ s ∈ a.states := by
  simp only [ordered,states,List.mem_append,List.mem_map,List.mem_filter]
  constructor
  · rintro (⟨x,⟨m,_⟩,rfl⟩|h)
    · exact .inl ⟨x,m,rfl⟩
    · exact .inr h
  · rintro (⟨x,m,rfl⟩|h)
    · by_cases e : x.state ∈ a.settled.map Prod.fst
      · exact .inr (List.mem_map.mp e)
      · exact .inl ⟨x,⟨m,by simp [e]⟩,rfl⟩
    · exact .inr h

def Deck.join (a b : Deck) : Deck :=
  ⟨a.todo ++ b.todo, a.settled ++ b.settled, a.failed || b.failed⟩

def child : Result State → Deck
  | .ok t => .seed t
  | .error _ => {failed := true}

def edges (s : State) (n : Normal) : List Label → Deck
  | [] => {}
  | l :: ls => (child (execute Round.program s n l)).join (edges s n ls)

def close (s : State) (n : Option Normal) : Deck := {settled := [(s,n)]}
def keep (x : Leaf) : Deck := {todo := [x]}

def priority (h : Target) (s : State) (n : Normal) (xs : List Label) :=
  if n.node.point == 301 && (Occurrence.limitOf s).isSome then
    ranked (Occurrence.priority s h) xs
  else if [33,53,54,501,508].contains n.node.point then
    ranked (Sources.targetSources n.node (nextTokens h s)) xs
  else xs

theorem priority_mem (h s n xs l) : l ∈ priority h s n xs ↔ l ∈ xs := by
  unfold priority
  split <;> (try split) <;> simp [ranked_mem]

/-- 固定原动作的每个参数，先筛绑定和发布，再拼标签，末尾依正式次序去重。 -/
def remaining (fast : Bool) (h : Target) (s : State) (n : Normal) (visited : List Label) :=
  let raw := if fast then Action.fastRows h s n visited else Action.rows h s n visited
  let xs := (raw.filter (fun vs => EffectSupport.keep h s n vs && Interval.keep h s n vs)).map (Label.mk n.mode)
  Space.uniq (if fast then priority h s n xs else xs)

theorem remaining_legal {fast h s n ls l} (mem : l ∈ remaining fast h s n ls) :
    l ∈ n.labels ∧ l ∉ ls := by
  rw [remaining,Space.mem_uniq] at mem
  split at mem
  · rw [priority_mem] at mem
    obtain ⟨vs,g,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,b,_⟩ := Action.fastRows_iff.mp (List.mem_filter.mp g).1
    exact ⟨List.mem_map.mpr ⟨vs,(Cards.reduce_iff ..).mp a |>.1,rfl⟩,b⟩
  · obtain ⟨vs,g,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,b,_⟩ := Action.rows_iff.mp (List.mem_filter.mp g).1
    exact ⟨List.mem_map.mpr ⟨vs,a,rfl⟩,b⟩

theorem remaining_complete {h s n ls l t} (hl : l ∈ n.labels) (miss : l ∉ ls)
    (e : execute Round.program s n l = .ok t) (tail : Interval.CanFinish h t) :
    l ∈ remaining false h s n ls := by
  have fit := Interval.fits_tail tail
  obtain ⟨vs,m,rfl⟩ := List.mem_map.mp hl
  apply (Space.mem_uniq ..).mpr
  exact List.mem_map.mpr ⟨vs,List.mem_filter.mpr
    ⟨Action.rows_iff.mpr ⟨m,miss,Action.keep_execute e fit⟩,
      Bool.and_eq_true_iff.mpr ⟨(EffectSupport.exact_effect e).mpr fit,
        Interval.supported e tail⟩⟩,rfl⟩

/-- 扫原下标判缺口。只比较已访值，不物化未选择的标签。 -/
def hasGap (fast before : Bool) (n : Normal) (ls : List Label) :=
  if fast || before then false else
    let seen := (ls.filter (·.mode == n.mode)).map Label.values
    (List.range n.dom.card).any fun i => (n.dom.nth? i).any fun vs => !seen.contains vs

theorem gap_of_missing {n ls l} (m : l ∈ n.labels) (no : l ∉ ls) :
    hasGap false false n ls = true := by
  obtain ⟨vs,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp hi).choose
  apply List.any_eq_true.mpr
  refine ⟨i,List.mem_range.mpr (by rw [Space.Domain.card_eq]; exact bound),?_⟩
  simp only [Space.Domain.nth_eq,hi,Option.any,Bool.not_eq_true',List.contains_iff]
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := List.contains_iff.mp hit
  obtain ⟨⟨mode,values⟩,m,e⟩ := List.mem_map.mp h
  obtain ⟨mem,eq⟩ := List.mem_filter.mp m
  have hm : mode = n.mode := beq_iff_eq.mp eq
  change values = vs at e
  subst mode values
  exact no mem

def holding (fast : Bool) (h : Target) (s : State) (n : Normal)
    (before : Bool) (visited chosen : List Label) (miss : Bool) : Deck :=
  let leaf : Leaf := ⟨s,some ⟨n,visited ++ chosen,some h,before || !fast⟩⟩
  if fast || before then keep leaf
  else if miss then (keep leaf).join (close s (some n))
  else close s (some n)

/-- 只把真正执行的行计入 visited。其余位置由原域及同一父状态恢复。 -/
def batch (fast : Bool) (h : Target) (s : State) (n : Normal) (visited : List Label)
    (before : Bool) : Deck :=
  let chosen := remaining fast h s n visited
  (holding fast h s n before visited chosen (hasGap fast before n (visited ++ chosen))).join
    (edges s n chosen)

def fresh (fast : Bool) (h : Target) (s : State) : Result (Option Normal) → Deck
  | .error _ => {failed := true}
  | .ok none => close s none
  | .ok (some n) => batch fast h s n [] false

def idle (fast : Bool) (h : Target) (x : Leaf) : Bool :=
  !fits h x.state || (fast && (exactView h x.state || x.tried == some h))

def advance (fast : Bool) (h : Target) (x : Leaf) : Deck :=
  if idle fast h x then keep x
  else match x.rest with
    | none => fresh fast h x.state (normalize Round.program x.state)
    | some (n,ls) => batch fast h x.state n ls x.parked

def sweep (fast : Bool) (h : Target) : List Leaf → Deck
  | [] => {}
  | x :: xs => (advance fast h x).join (sweep fast h xs)

def wave (fast : Bool) (h : Target) (a : Deck) :=
  (sweep fast h a.todo).join {settled := a.settled, failed := a.failed}

def pump (fast : Bool) (h : Target) : Nat → Deck → Deck
  | 0, a => a
  | d+1, a => pump fast h d (wave fast h a)

end Joint.Frontier
