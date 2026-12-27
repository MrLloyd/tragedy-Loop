import Rules.ZoneTrace
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

theorem filter_keys {xs : List V} {f : V → Option V} (u : uniqueKeys xs)
    (test : ∀ a ∈ xs, ∀ b ∈ xs, ∀ x, f a = some x → f b = some x → key a = key b) :
    (xs.filterMap f).Nodup := by
  unfold uniqueKeys at u
  induction xs with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp u
    have small := ih rest (fun x hx y hy => test x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rw [List.filterMap_cons]
    cases h : f a with
    | none => exact small
    | some x =>
      apply List.nodup_cons.mpr
      refine ⟨?_,small⟩
      intro m
      obtain ⟨b,hb,e⟩ := List.mem_filterMap.mp m
      exact miss (List.mem_map.mpr ⟨b,hb,(test a (List.mem_cons_self ..) b
        (List.mem_cons_of_mem _ hb) x h e).symm⟩)

def slot (owner : V) : V → Option V
  | .pair (.pair i _) (.pair _ (.just t)) =>
    if (i == V.key "席" "J") == (owner == V.key "席" "J") then some t else none
  | _ => none

theorem slot_is {a o z} (good : physical a) (h : slot o a = some z) :
    ∃ f, a = flatCard (key a) z f ∧ team (key a) = (o == V.key "席" "J") := by
  rcases good with ⟨i,s,rfl,_⟩|⟨i,t,rfl⟩|⟨i,t,rfl⟩
  · cases i <;> contradiction
  all_goals
    cases i <;> try contradiction
    simp [slot,flatCard,location] at h
    obtain ⟨hh,rfl⟩ := h
    exact ⟨_,rfl,hh⟩

theorem slot_distinct {r w} (u : uniqueKeys (items r "zones")) (book : Book (items r "zones") w)
    (good : ∀ x ∈ items r "zones", physical x) (o : V) : (occupied o r).Nodup := by
  apply filter_keys (f := slot o) u
  intro a ha b hb z x y
  obtain ⟨f,ea,ta⟩ := slot_is (good _ ha) x
  obtain ⟨g,eb,tb⟩ := slot_is (good _ hb) y
  exact book.unique _ _ _ f g (ea ▸ ha) (eb ▸ hb) (ta.trans tb.symm)

theorem reachable_deal {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : DealState s.now := by
  have book := (traced init reach).1
  obtain ⟨u,all⟩ := reachable_ids init reach
  obtain ⟨_,_,_,phys⟩ := reachable_kit init reach
  refine ⟨⟨u,book.marks⟩,fun i _ => slot_distinct u book phys i,?_⟩
  intro a mem
  obtain ⟨i,k,n,eq,seat,pos,auth,physical⟩ := all a mem
  rcases physical with ⟨id,w,rfl,h⟩|⟨id,z,rfl⟩|⟨id,z,rfl⟩
  · exact ⟨i,k,n,w,eq,seat,pos,auth,.inl ⟨h,rfl⟩⟩
  · exact ⟨i,k,n,"暗置",eq,seat,pos,auth,.inr ⟨by simp,z,rfl,book.proved _ _ _ mem⟩⟩
  · exact ⟨i,k,n,"明置",eq,seat,pos,auth,.inr ⟨by simp,z,rfl,book.proved _ _ _ mem⟩⟩

end Rule.Zone
