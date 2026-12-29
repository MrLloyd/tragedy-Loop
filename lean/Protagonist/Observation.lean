import Rules.Protocol
import Rules.Round
import Space.SafetyExact

/-! 协议两端都用结构相等。分号只拆盘面，公开事件名与说明始终保留原字。 -/
namespace Joint
open Rule Machine

abbrev Msg := String × List String

structure View where
  seat : String
  msgs : List Msg
  /-- 同一授权矩阵的一列，保留同组其他授权席有回执时的零。 -/
  counts : List Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Target := List View

def panelRows (args : List String) : List (List String) :=
  let step := fun (acc : List (List String) × List String) x =>
    if x == ";" then (acc.2.reverse :: acc.1, []) else (acc.1, x :: acc.2)
  let (rows,last) := args.foldl step ([],[])
  if last.isEmpty then rows.reverse else rows.reverse ++ [last.reverse]

def ordered (xs : List (List String)) := xs.mergeSort (fun a b => compare a b != .gt)

def paired : List String → List (List String)
  | a::b::xs => [a,b] :: paired xs
  | [] => []
  | [a] => [[a]]

def canonRow : List String → List String
  | "标志"::k::"="::xs => "标志"::k::"="::xs.mergeSort
  | row => row

def canon (m : Msg) : Msg := (m.1, match m.1 with
  | "盘面" => (ordered ((panelRows m.2).map canonRow)).flatMap (· ++ [";"])
  | "手牌" | "复原" => (ordered (paired m.2)).flatten
  | "终局" | "资格" | "同身份" => m.2.mergeSort
  | _ => m.2)

def visible (s : State) (i : String) : List Msg :=
  s.log.flatMap fun e => (project i e.messages).map canon

def groupColumn (groups : List (List Nat)) (index : Nat) :=
  groups.map fun g => g[index]?.getD 0

def groupsOf (h : Target) (s : State) :=
  Rule.Protocol.choiceGroups (h.map View.seat) s.log

def fits (h : Target) (s : State) : Bool :=
  let groups := groupsOf h s
  h.zipIdx.all fun (v,k) =>
    decide (visible s v.seat <+: v.msgs ∧ groupColumn groups k <+: v.counts)

def exactView (h : Target) (s : State) : Bool :=
  let groups := groupsOf h s
  h.zipIdx.all fun (v,k) =>
    decide (visible s v.seat = v.msgs ∧ groupColumn groups k = v.counts)

theorem visible_observe (s : State) (i : String) :
    (observe s i s.log.length).map (List.map canon) = some (visible s i) := by
  simp [observe, visible, List.map_flatMap]

theorem visible_record (s : State) (i : String) (l ms r pc) :
    visible (record s l ms r pc) i = visible s i ++ (project i ms).map canon := by
  simp [visible, record]

theorem visible_step {s t : State} {l : Label} (i : String)
    (e : step Round.program s l = .ok t) : visible s i <+: visible t i := by
  obtain ⟨ms,log,_⟩ := Space.Safety.exact_event e
  simp [visible, log]

theorem group_step {s t : State} {l : Label} (h : Target) (k : Nat)
    (e : step Round.program s l = .ok t) :
    groupColumn (groupsOf h s) k <+: groupColumn (groupsOf h t) k := by
  obtain ⟨ms,log,_⟩ := Space.Safety.exact_event e
  simp only [groupsOf, groupColumn, Rule.Protocol.choiceGroups, log, List.filterMap_append,
    List.map_append]
  exact List.prefix_append ..

theorem fits_of_replay {s t : State} {ls : List Label} {h : Target}
    (r : replay Round.program s ls = .ok t) (hit : exactView h t = true) :
    fits h s = true := by
  unfold fits
  unfold exactView at hit
  apply List.all_eq_true.mpr
  rintro ⟨v,k⟩ hv
  apply decide_eq_true
  have last := of_decide_eq_true (List.all_eq_true.mp hit (v,k) hv)
  rw [← last.1, ← last.2]
  have path := replay_reach r
  clear r hit last
  induction path with
  | initial => exact ⟨List.prefix_rfl,List.prefix_rfl⟩
  | extend _ e ih => exact ⟨ih.1.trans (visible_step _ e), ih.2.trans (group_step _ _ e)⟩

end Joint
