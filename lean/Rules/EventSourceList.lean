import Rules.EventSourceHistory
namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Death Invariant
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def Unique (v : V) := ∀ k t xs, v = .many k t xs → xs.Nodup

theorem nodup_numbers {xs} (h : (xs : List Nat).Nodup) : Unique (numbers xs) := by
  intro k t ys eq
  cases eq
  exact h.map V.n (fun _ _ ne e => ne (V.n.inj e))

theorem unique_block {ids n v} (h : ∃ width, v = numbers (issued ids n width)) :
    Unique v := by
  obtain ⟨width,rfl⟩ := h
  exact nodup_numbers (block ids n width).2.1

theorem read_unique {lib s env k v}
    (h : (items s.now k).Nodup) (read : eval lib s env (f k) = .ok v) : Unique v := by
  have eq := need_hit (show readAt s .now k = .ok v by rw [f,eval.eq_3] at read; exact read)
  intro tag t xs same
  rw [items,eq,same] at h
  exact h

theorem empty_unique {lib s env v}
    (e : eval lib s env (.empty .seq .nat) = .ok v) : Unique v := by
  rw [E.empty,eval.eq_1] at e
  cases e
  exact nodup_numbers (xs := []) (by simp)

theorem one_unique {lib s env v} (e : eval lib s env one = .ok v) : Unique v := by
  obtain ⟨_,_,rfl⟩ := Event.Bound.one_result e
  intro _ _ _ eq
  cases eq
  simp

theorem all_forms {s n mid ids env x result} (read : Read s n mid ids)
    (before : prior n "sources" = true) (old : Sources s)
    (kind : x ∈ sourceForms)
    (out : eval Round.program.library (view mid) env x = .ok result) : Unique result := by
  have kept : (items (view mid).now "sources").Nodup := by
    rw [items,view,restrict,visible_lookup source_visible.2.2.1,read.priorField "sources" before]
    exact old
  simp only [sourceForms,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact one_unique out
  · exact empty_unique out
  · exact unique_block (series_value read.frozen (by decide : "五号" ≠ "累计." ++ "五号") out)
  · exact unique_block (series_value read.frozen (by decide : "来源序" ≠ "累计." ++ "来源序") out)
  · exact unique_block (dusk_value read.frozen out)
  all_goals
    rcases Event.Bound.cond_result out with yes | no <;>
      first | exact one_unique yes | exact one_unique no | exact empty_unique no |
        exact read_unique kept yes | exact read_unique kept no

theorem reachable_sources {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Sources s := by
  induction reachable with
  | initial =>
    have seed : first.now.lookup "sources" = some (numbers []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    simp [Sources,items,seed,numbers]
  | @extend s u l prev edge ih =>
    obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,_,m,_⟩ := normalized_offer norm
    obtain ⟨env,_,bound,_⟩ := executed_event run
    have full := (Invariant.reachable_layout init prev).1
    have valid := (checked m).1
    simp only [sourceCheck,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at valid
    rcases valid with (fixed|reset)|⟨prior,x,kind,w⟩
    · rw [Sources,items,same_field run fixed]; exact ih
    · simp [Sources,items,cleared run reset,numbers]
    · obtain ⟨mid,ids,value,read,e,look⟩ := committed full m run bound w
      have nd := all_forms read prior ih kind e
      rw [Sources,items,look]
      cases value <;> first | exact nd _ _ _ rfl | exact List.nodup_nil

end Rule.Source
