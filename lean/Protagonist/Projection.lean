import Protagonist.Fairness

/-! 固定原串和原始标签列量化，投影在发布时进行。 -/
namespace Joint
open Rule Machine Lean

def OriginalHistory (q : Query) (w : String) (r : List Label) : Prop :=
  ∃ j s t, Json.parse w = .ok j ∧ Start q j s ∧ replay Round.program s r = .ok t ∧
    exactView q.target t = true

theorem restore_path {q j s t ls} (start : Start q j s)
    (run : replay Round.program s ls = .ok t) : t.log.map Event.label = ls := by
  have empty : s.log = [] := by
    cases eq : Casting.parse j with
    | error _ =>
      have e := start_iff.mpr start
      simp [begin?,eq,Except.isOk,Except.toBool,pure,Except.pure] at e
      cases e
    | ok row =>
      obtain ⟨u,h,_,_,noLog⟩ := Installed.initial eq
      rw [start.1] at h
      cases h
      exact noLog
  simpa only [empty,List.length_nil,List.drop_zero] using forest_labels run

theorem per_history {s : Session} (base : s.Covered) (w : String) (r : List Label) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧ ∃ x ∈ t.saved, x.writing = w ∧ x.path = r) ↔
    OriginalHistory s.plan.q w r := by
  constructor
  · rintro ⟨n,t,reply,run,x,hx,rfl,rfl⟩
    obtain ⟨parse,root,init,reach,view⟩ := (Session.history_union_iff base x).mp ⟨n,t,reply,run,hx⟩
    obtain ⟨ls,replayed⟩ := reach_replay reach
    exact ⟨_,_,_,parse,init,by rw [Hit.path,restore_path init replayed]; exact replayed,view⟩
  · rintro ⟨j,root,u,parse,init,replayed,view⟩
    let x : Hit := ⟨w,j,u⟩
    obtain ⟨n,t,reply,run,hx⟩ := (Session.history_union_iff base x).mpr
      ⟨parse,root,init,replay_reach replayed,view⟩
    exact ⟨n,t,reply,run,x,hx,rfl,restore_path init replayed⟩

theorem additions_iff (seen : List String) (xs : List Hit) (k : String) :
    k ∈ (additions seen xs).map Hit.key ↔ k ∉ seen ∧ k ∈ xs.map Hit.key := by
  induction xs generalizing seen with
  | nil => simp [additions]
  | cons x xs ih =>
    rw [additions]
    by_cases he : k = x.key
    · subst k
      split <;> rename_i h <;> simp at h <;> simp [ih,h]
    · split <;> simp [ih,he]

theorem additions_unique (seen : List String) (xs : List Hit) :
    ((additions seen xs).map Hit.key).Nodup := by
  induction xs generalizing seen with
  | nil => simp [additions]
  | cons x xs ih =>
    rw [additions]
    split
    · exact ih _
    · rw [List.map_cons,List.nodup_cons,additions_iff]
      exact ⟨by simp,ih _⟩

theorem report_iff {s t : Session} {n reply} (base : s.Covered)
    (run : s.run n = .ok (t,reply)) :
    ∃ batch : List Hit, reply = Json.mkObj [("version",toJson s.version),("status",.str "partial"),
          ("results",toJson (batch.map Hit.wire)),("complete",.bool false)] ∧
      (batch.map Hit.key).Nodup ∧
      (∀ k, k ∈ batch.map Hit.key ↔ k ∉ s.keys ∧ k ∈ t.keys) ∧
      (∀ x ∈ batch, ValidHit s.plan.q x) := by
  obtain ⟨covered,plan,_,_,_,delta,saved⟩ := Session.run_covered base run
  have advance := Session.run_steps base.ready n
  rw [run] at advance
  have e : s.advance n = .ok t := advance.symm
  simp only [Session.run,base.ready,e,Bind.bind,Except.bind,pure,Except.pure,
    Except.ok.injEq,Prod.mk.injEq,true_and] at run
  have take : t.saved.take (t.saved.length - s.saved.length) = delta := by simp [saved]
  rw [take] at run
  refine ⟨additions s.keys delta.reverse,run.symm,additions_unique ..,?_,?_⟩
  · intro k
    rw [additions_iff]
    simp only [Session.mem_keys,saved,List.map_reverse,List.mem_reverse,List.mem_map,
      List.mem_append,or_and_right,exists_or]
    exact ⟨fun h => ⟨h.1,.inl h.2⟩,fun h => ⟨h.1,h.2.resolve_right h.1⟩⟩
  · have sub : ∀ (ys : List Hit) (seen : List String), additions seen ys ⊆ ys := by
      intro ys
      induction ys with
      | nil => simp [additions]
      | cons x xs ih =>
        intro seen
        rw [additions]
        split
        · exact List.Subset.trans (ih _) (List.subset_cons_of_subset _ (List.Subset.refl _))
        · exact List.cons_subset_cons _ (ih _)
    intro x hx
    rw [← plan]
    apply covered.sound
    rw [saved]
    exact List.mem_append_left _ (List.mem_reverse.mp (sub _ _ hx))

end Joint
