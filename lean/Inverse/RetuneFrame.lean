import Inverse.OpeningReads
import Inverse.SharedChecks
import Space.CostTrace

/-! 仙人限度替换。用同一组字段关系逐步模拟正式初始写入与开局程序。
    见 docs/inverse/opening-rules.md 第 5 节。冻结快照与历史行不丢弃。 -/
namespace Inverse.Retune
open Rule Rule.Machine Rule.Space.Cost

def RowEq (r t : Row) : Prop :=
  ∀ k, k ≠ "extra.limit" → k ≠ "title" → r.lookup k = t.lookup k

inductive PastEq : List Row → List Row → Prop where
  | nil : PastEq [] []
  | cons {r t rs ts} : RowEq r t → PastEq rs ts → PastEq (r :: rs) (t :: ts)

structure FrameEq (s t : Snapshot) : Prop where
  now : RowEq s.now t.now
  frozen : RowEq s.frozen t.frozen
  past : PastEq s.past t.past

structure StateEq (s t : State) : Prop where
  now : RowEq s.now t.now
  pc : s.pc = t.pc
  past : PastEq (s.log.map Event.after) (t.log.map Event.after)
  messages : s.log.map Event.messages = t.log.map Event.messages
  control : s.log.map Event.next = t.log.map Event.next

theorem StateEq.frame {s t : State} (h : StateEq s t) :
    FrameEq (snapshot s) (snapshot t) := ⟨h.now,h.now,h.past⟩

theorem PastEq.snoc {rs ts r t} (h : PastEq rs ts) (u : RowEq r t) :
    PastEq (rs ++ [r]) (ts ++ [t]) := by
  induction h with
  | nil => exact .cons u .nil
  | cons h _ ih => exact .cons h ih

theorem StateEq.record {s t : State} {r u : Row} (h : StateEq s t) (w : RowEq r u)
    (l : Label) (ms : List Message) (pc : Control.Cursor) :
    StateEq (Machine.record s l ms r pc) (Machine.record t l ms u pc) := by
  refine ⟨w,rfl,?_,?_,?_⟩
  · simpa only [Machine.record,List.map_append,List.map_cons,List.map_nil] using h.past.snoc w
  · simp only [Machine.record,List.map_append,List.map_cons,List.map_nil,h.messages]
  · simp only [Machine.record,List.map_append,List.map_cons,List.map_nil,h.control]

private theorem lookup_filter (r : Row) (p : String → Bool) (k : String) :
    (r.filter (fun kv => p kv.1)).lookup k = if p k then r.lookup k else none := by
  induction r with
  | nil => simp
  | cons hd tail ih =>
    obtain ⟨j,v⟩ := hd
    by_cases h : k = j
    · subst j
      cases hg : p k <;> simp [hg,List.lookup_cons,ih]
    · cases hg : p j <;> simp [hg,List.lookup_cons,beq_eq_false_iff_ne.mpr h,ih]

theorem RowEq.visible {r t : Row} (h : RowEq r t) (σ : Schema) (p : Nat) (w : View) :
    RowEq (visibleRow σ p w r) (visibleRow σ p w t) := by
  intro k h1 h2
  unfold visibleRow
  rw [lookup_filter r (fun j => (grant σ p w j).isSome),
    lookup_filter t (fun j => (grant σ p w j).isSome),h k h1 h2]

private theorem past_read {rs ts : List Row} (h : PastEq rs ts) (σ : Schema) (p : Nat)
    (k : String) (h1 : k ≠ "extra.limit") (h2 : k ≠ "title") :
    (rs.map (visibleRow σ p .past)).mapM (fun r => need ("缺历史字段 " ++ k) (r.lookup k)) =
    (ts.map (visibleRow σ p .past)).mapM (fun r => need ("缺历史字段 " ++ k) (r.lookup k)) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons,List.mapM_cons,ih,h.visible σ p .past k h1 h2]

theorem FrameEq.read {s t : Snapshot} (h : FrameEq s t) (σ : Schema) (p : Nat) :
    ∀ w k, k ≠ "extra.limit" → k ≠ "title" →
      readAt (restrict σ p s) w k = readAt (restrict σ p t) w k := by
  intro w k h1 h2
  cases w with
  | now => simp only [readAt,restrict,h.now.visible σ p .now k h1 h2]
  | frozen => simp only [readAt,restrict,h.frozen.visible σ p .frozen k h1 h2]
  | past => simp only [readAt,restrict,past_read h.past σ p k h1 h2]

abbrev view (s : Snapshot) (point : Nat) := restrict Round.program.schema point s

theorem FrameEq.expr {s t : Snapshot} (h : FrameEq s t) (point : Nat)
    {e : E} (he : e ∈ OpeningReads.terms) (env : Row) :
    eval Round.program.library (view s point) env e =
      eval Round.program.library (view t point) env e :=
  OpeningReads.eval_eq (h.read _ _) he env

theorem FrameEq.node {s t : Snapshot} (h : FrameEq s t)
    {n : Node} (hn : n ∈ OpeningReads.openingNodes)
    {e : E} (he : e ∈ OpeningReads.nodeTerms n) (env : Row) :
    eval Round.program.library (view s n.point) env e =
      eval Round.program.library (view t n.point) env e :=
  OpeningReads.node_eval_eq (h.read _ _) hn he env

private theorem update {r t : Row} (h : RowEq r t) (k : String) (v : V) :
    RowEq (overwrite r k v) (overwrite t k v) := by
  intro j h1 h2
  by_cases he : j = k
  · subst j
    simp [overwrite]
  · rw [overwrite_other _ _ _ _ he,overwrite_other _ _ _ _ he,h j h1 h2]

theorem FrameEq.install {s t u : Snapshot} (h : FrameEq s t)
    {σ : Schema} {p : Nat} {xs : Row} (run : Rule.install σ p s xs = .ok u) :
    ∃ v, Rule.install σ p t xs = .ok v ∧ FrameEq u v := by
  induction xs generalizing s t with
  | nil =>
    cases run
    exact ⟨_,rfl,h⟩
  | cons x xs ih =>
    obtain ⟨k,val⟩ := x
    rw [Rule.install] at run ⊢
    split at run
    · contradiction
    · rename_i fresh
      rw [if_neg fresh]
      simp only [put] at run ⊢
      by_cases grant : allow σ p k = some val.ty ∧ val.valid = true
      · simp only [if_pos grant] at run ⊢
        exact ih (s := {s with now := overwrite s.now k val})
          ⟨update h.now k val,h.frozen,h.past⟩ run
      · simp only [if_neg grant] at run
        contradiction

theorem mapM_eq {α β : Type} {xs : List α} {f g : α → Result β}
    (eq : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,eq a List.mem_cons_self,
      ih (fun x hx => eq x (List.mem_cons_of_mem a hx))]

theorem filterM_eq {α : Type} {xs : List α} {f g : α → Result Bool}
    (eq : ∀ a ∈ xs, f a = g a) : xs.filterM f = xs.filterM g := by
  have same (acc : List α) : List.filterAuxM f xs acc = List.filterAuxM g xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterAuxM,eq x List.mem_cons_self,
        ih (fun z hz => eq z (List.mem_cons_of_mem x hz))]
  simp only [List.filterM,same]

end Inverse.Retune
