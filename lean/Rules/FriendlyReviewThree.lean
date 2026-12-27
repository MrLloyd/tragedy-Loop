import Rules.FriendlyReviewRow
namespace Rule.Friendly.Evidence.Log
open Space Safety Cost Machine Casting Round Retry
set_option maxRecDepth 7000
set_option maxHeartbeats 850000

theorem Stable.symm {r t} (h : Stable r t) : Stable t r := fun k m => (h k m).symm
theorem Stable.trans {r t u} (h : Stable r t) (g : Stable t u) : Stable r u :=
  fun k m => (h k m).trans (g k m)
theorem Stable.const {r} : Stable r r := fun _ _ => rfl

theorem stable_facts {s t : State} {x p q old fresh}
    (left : Witness (atPoint s 200) x p old)
    (right : Witness (atPoint t 200) x q fresh)
    (same : Stable t.now s.now) : fresh.c.now.facts = old.c.now.facts := by
  have a := from_witness left _ 0 same
  have b := from_witness right t.now 0 Stable.const
  exact Except.ok.inj (b.symm.trans a)

theorem row_slot {s : State} {x p r} (w : Witness (atPoint s 200) x p r)
    {old : Row} (i : Nat) (same : old.lookup "meter" = s.now.lookup "meter") :
    eval menuLib (plain (pastRow old)) (argsAt x i) Stock.meter = .ok (.n r.c.now.ex) := by
  have read : (plain (pastRow old)).now.lookup "meter" = (atPoint s 200).now.lookup "meter" :=
    (past_lookup old (by decide)).trans (same.trans (now_lookup s (by decide)).symm)
  have done := w.slot []
  simp only [Stock.meter,Casting.get,f,E.n,eval.eq_1,eval.eq_3,eval.eq_5,readAt,read] at done ⊢
  exact done

structure Three (s m d t : State) (key : V) : Prop where
  submit : ∃ l, step program s l = .ok m
  reject : ∃ l, step program m l = .ok d
  finish : ∃ l, step program d l = .ok t
  first : Stable m.now s.now
  second : Stable d.now m.now
  last : Stable t.now d.now
  pre : Marker m.now s.log.length none
  entered : Marker d.now m.log.length (some key)
  post : Marker t.now d.log.length none
  same : m.now.lookup "meter" = s.now.lookup "meter"
  paid : d.now.lookup "meter" = t.now.lookup "meter"

theorem projection {s m d t key} (edges : Three s m d t key)
    {x p q old fresh} (left : Witness (atPoint s 200) x p old)
    (right : Witness (atPoint t 200) x q fresh)
    (before : Readable program.schema 200 (atPoint s 200))
    (after : Readable program.schema 200 (atPoint t 200)) :
    fresh.h = old.h ++ [⟨old.c.now,none⟩] ++ [⟨fresh.c.now,some key⟩] ++ [⟨fresh.c.now,none⟩] := by
  obtain ⟨_,a⟩ := edges.submit
  obtain ⟨_,b⟩ := edges.reject
  obtain ⟨_,c⟩ := edges.finish
  have e1 := scan_snoc a x (stamp_stable edges.first) (actual_row edges.pre
    (from_witness left _ _ edges.first) (row_slot left _ edges.same))
  have e2 := scan_snoc b x (stamp_stable edges.second) (actual_row edges.entered
    (from_witness right _ _ edges.last.symm) (row_slot right _ edges.paid))
  have e3 := scan_snoc c x (stamp_stable edges.last) (actual_row edges.post
    (from_witness right _ _ Stable.const) (row_slot right _ rfl))
  apply inject
  simp only [List.map_append,List.map_cons,List.map_nil,witness_history after right,
    witness_history before left,e3,e2,e1]

theorem registered {s m d t key} (edges : Three s m d t key)
    {x p q old fresh} (left : Witness (atPoint s 200) x p old)
    (right : Witness (atPoint t 200) x q fresh)
    (before : Readable program.schema 200 (atPoint s 200))
    (after : Readable program.schema 200 (atPoint t 200))
    (wm : fresh.c.wm = old.c.wm)
    (level : fresh.c.now.ex = (afterRefusal old.c).now.ex)
    (gate : (fresh.c.wm → 30 ≤ fresh.c.now.ex) → fresh.gate = true) :
    Registered old fresh key := by
  have agree := stable_facts left right (edges.last.trans (edges.second.trans edges.first))
  have eq : fresh.c = afterRefusal old.c := by
    have f : (afterRefusal old.c).now.facts = old.c.now.facts := by unfold afterRefusal; split <;> rfl
    have w : (afterRefusal old.c).wm = old.c.wm := by unfold afterRefusal; split <;> rfl
    have ext : ∀ x y : Context, x.wm = y.wm → x.now.ex = y.now.ex → x.now.facts = y.now.facts → x = y := by
      rintro ⟨a,⟨b,c⟩⟩ ⟨d,⟨e,f⟩⟩ rfl rfl rfl; rfl
    exact ext _ _ (wm.trans w.symm) level (agree.trans f.symm)
  refine ⟨eq,⟨[⟨old.c.now,none⟩],[⟨fresh.c.now,none⟩],?_,?_,?_⟩,gate⟩
  · intro r m
    rw [List.mem_singleton] at m
    subst r
    exact ⟨same_point ..,rfl⟩
  · rw [← eq]
    intro r m
    rw [List.mem_singleton] at m
    subst r
    exact ⟨same_point ..,rfl⟩
  · rw [← eq]
    exact projection edges left right before after
end Rule.Friendly.Evidence.Log
