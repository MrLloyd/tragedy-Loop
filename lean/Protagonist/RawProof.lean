import Protagonist.RawSupport
import Protagonist.SlotRows
import Protagonist.Equivalence

namespace Joint.RawSupport
open Rule Machine SlotRelation Rule.Space.Safety

theorem slots_valid {r : Row} (v : Casting.Valid r) : slots r = true := by
  unfold slots
  split
  · rename_i g xs e
    have h := SlotRows.loaded v e
    have ok := (bag_iff g xs h.1).mpr h.2
    exact Bool.and_eq_true_iff.mpr ⟨g.necessary ok,ok⟩
  · rfl

theorem lookup_mem {r : Row} {k x} (m : r.lookup k = some x) : (k,x) ∈ r := by
  induction r with
  | nil => contradiction
  | cons a rs ih =>
    rcases a with ⟨n,v⟩
    by_cases eq : k = n
    · subst n; simp at m; subst v; simp
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons,show (k == n) = false by simp [eq]] using m))

theorem retained {σ : Schema} {w : Rule.View} {r t : Row} {k x msg}
    (m : need msg ((visibleRow σ 0 w r).lookup k) = .ok x)
    (h : (k,x) ∈ r → t.lookup k = r.lookup k) :
    need msg ((visibleRow σ 0 w t).lookup k) = .ok x := by
  cases e : (visibleRow σ 0 w r).lookup k with
  | none => rw [e] at m; contradiction
  | some v =>
    rw [e] at m
    cases m
    obtain ⟨g,rmem⟩ := read_scope (lookup_mem e)
    obtain ⟨ty,grant⟩ := Option.isSome_iff_exists.mp g
    rw [visible_lookup grant,h rmem,← visible_lookup grant r,e]
    rfl

theorem extends_initial {c root r}
    (init : Flow.beginGame Round.program Round.extra c = .ok root)
    (legal : Casting.parse c = .ok r) :
    PartialRead.Extends (FirstSupport.shot r)
      (restrict Round.program.schema 0 (snapshot root)) := by
  have fields : ∀ k x, (k,x) ∈ r → root.now.lookup k = r.lookup k := by
    intro k x mem
    apply Invariant.config_at_start init legal
    have shape := ((Casting.legal_iff c r).mp legal).2.1
    simp only [Casting.compatibleRow,Bool.and_eq_true,beq_iff_eq] at shape
    rw [← shape.1,List.map_map]
    exact List.mem_map.mpr ⟨(k,x),mem,rfl⟩
  obtain ⟨u,ok,_,_,logs⟩ := Installed.initial legal
  rw [init] at ok
  cases ok
  intro w k x hit
  cases w with
  | now => exact retained hit (fields k x)
  | frozen =>
    simp only [FirstSupport.shot,restrict,snapshot,readAt] at hit ⊢
    exact retained (w := .frozen) (σ := Round.program.schema) (r := r) (t := root.now)
      (k := k) (x := x) hit (fields k x)
  | past =>
    simp only [FirstSupport.shot,restrict,snapshot,readAt,logs,List.map_nil] at hit ⊢
    exact hit

theorem original {q : Query} {c root} (init : Start q c root) :
    reject q (Init.readFields (.ok c)) = false := by
  have begin := init.1
  unfold Flow.beginGame at begin
  obtain ⟨r,legal,_⟩ := SlotBridge.bindOK.mp begin
  obtain ⟨dec,v⟩ := (Casting.legal_iff c r).mp legal
  have f := FirstSupport.agrees init.2 (extends_initial init.1 legal)
  simp [reject,Init.readFields,Except.map,dec,f,slots_valid v,CastFilter.conflict,
    CastFilter.invalidParsed,CastFilter.allow_valid v]

theorem empty (q : Query) (w : String)
    (denied : reject q (Init.readFields (Lean.Json.parse w)) = true)
    (j : Lean.Json) (p : Lean.Json.parse w = .ok j) : begin? q j = .ok none := by
  obtain ⟨o,run⟩ := begin_total q j
  cases o with
  | none => exact run
  | some s => rw [p,original (start_iff.mp run)] at denied; contradiction

end Joint.RawSupport
