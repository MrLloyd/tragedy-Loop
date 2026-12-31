import Protagonist.CastWireSubset

/-! 正式 F1.A 的姓名顺序、获配卡唯一性和实际书写。 -/
namespace Joint.CastWire
open Lean Rule CastStage SlotRelation SlotValid
open Rule.Casting hiding card

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

theorem read_roster (s : Seed) (g : Input) (d : Digits) (l : Library) (e : Row) :
    eval l (view (expected s g d)) e roster =
      .ok (.many .seq castT (d.ns.map (card g (d.given g)))) := by
  rw [roster,f,eval]
  change need "缺字段 roster" ((visibleRow schema 0 .now (expected s g d)).lookup "roster") = _
  rw [Rule.Space.Safety.visible_lookup (t := seqT castT) (by rfl)]
  rfl

theorem name_fold (r : Row) (g : Input) (u : Given) (ns : List String) (accum : List V) :
    (ns.map (card g u)).foldlM (addName r) (.many .seq cardT accum) =
      .ok (.many .seq cardT (accum ++ ns.map (V.key "卡"))) := by
  induction ns generalizing accum with
  | nil => simp; rfl
  | cons k ks ih =>
    have one : addName r (.many .seq cardT accum) (card g u k) =
        .ok (.many .seq cardT (accum ++ [.key "卡" k])) := by
      simp [addName,acc,v,E.cat,E.one,E.first,eval,need,List.lookup_cons,card,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange]
    rw [List.map_cons,List.foldlM_cons,one]
    have tail := ih (accum ++ [.key "卡" k])
    rw [List.append_assoc] at tail
    exact tail

theorem distinct_names (ok : Valid (expected s g d)) : d.ns.Nodup := by
  have body : eval afterA (view (expected s g d)) unitRow nameDef.body =
      .ok (.many .seq cardT (d.ns.map (V.key "卡"))) := by
    change eval _ _ _ (.fold _ _ roster (.lit _) _) = _
    rw [eval,read_roster,eval]
    exact name_fold (expected s g d) g (d.given g) d.ns []
  have loc : locate "F1.A" library = some (nameDef,afterA) := rfl
  obtain ⟨ns,distinct,read,_⟩ := cardRead ok
  have expr := ((root loc).mp read).2.2.2.1
  have h : d.ns.map (V.key "卡") = ns.map (V.key "卡") :=
    (V.many.inj (Except.ok.inj (body.symm.trans expr))).2.2
  have eq := (List.map_inj_right (fun x y e => (V.key.inj e).2)).mp h
  exact eq.symm ▸ distinct

theorem reordered (dec : Decoded s g cap i d) : d.ns.Perm g.names := by
  have final := dec.2.2.2.2.2.2
  obtain ⟨_,right,small⟩ := product_at final
  have pos : 0 < (Family.permutations (s.calendar.map Prod.fst)).size := by
    apply Nat.pos_of_ne_zero
    intro zero
    simp [zero] at small
  exact ((Family.permutations g.names).exact d.ns).mpr
    ⟨_,(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm]),right⟩

theorem alt_shape (dec : Decoded s g cap i d) :
    d.alt = [] ∨ "局外人" ∈ g.names ∧ ∃ k, d.alt = [("局外人",Slot.mk k none [])] := by
  have h := dec.2.2.2.1
  unfold outside at h
  split at h
  · rename_i yes
    have mem := List.mem_of_getElem? h
    obtain ⟨k,_,eq⟩ := List.mem_map.mp mem
    exact Or.inr ⟨List.contains_iff_mem.mp yes,k,eq.symm⟩
  · exact Or.inl (List.mem_singleton.mp (List.mem_of_getElem? h))

theorem basic_sub (ns : List String) (xs : List Slot) :
    ((ns.zip xs).map Prod.fst).Sublist ns := by
  induction ns generalizing xs with
  | nil => simp
  | cons a ns ih =>
    cases xs with
    | nil => simp
    | cons x xs => exact (ih xs).cons₂ a

theorem basic_names {a : String} (mem : a ∈ (named g.sorted d.raw).map Prod.fst) :
    a ∈ g.names ∧ a ≠ "局外人" ∧ a ≠ "模仿犯" := by
  have seen := g.order.subset ((basic_sub _ d.raw).subset mem)
  simpa [Input.cards,Make.ordinary,and_assoc] using seen

theorem given_names (dec : Decoded s g cap i d) {a : String}
    (mem : a ∈ (d.given g).map Prod.fst) :
    a ∈ d.ns ∧ a ≠ "模仿犯" := by
  rw [Digits.given,List.map_append,List.mem_append] at mem
  rcases mem with h|h
  · obtain ⟨has,_,ne⟩ := basic_names h
    exact ⟨(reordered dec).symm.subset has,ne⟩
  · rcases alt_shape dec with eq|⟨has,k,eq⟩
    · simp [eq] at h
    simp [eq] at h
    rw [h]
    exact ⟨(reordered dec).symm.subset has,by decide⟩

theorem given_distinct (dec : Decoded s g cap i d) (ok : Valid (expected s g d)) :
    ((d.given g).map Prod.fst).Nodup := by
  have names := (reordered dec).nodup (distinct_names ok)
  have ordinary : g.cards.Nodup := List.Pairwise.filter _ names
  have core : ((named g.sorted d.raw).map Prod.fst).Nodup :=
    (basic_sub _ _).nodup (g.order.symm.nodup ordinary)
  rw [Digits.given,List.map_append]
  rcases alt_shape dec with eq|⟨_,k,eq⟩
  · simpa [eq]
  rw [eq,List.map_cons,List.map_nil,List.Nodup,List.pairwise_append]
  exact ⟨core,by simp,fun x hx y hy => by
    have ne := (basic_names hx).2.1
    have e : y = "局外人" := List.mem_singleton.mp hy
    exact e.symm ▸ ne⟩

theorem written_card (dec : Decoded s g cap i d) (ok : Valid (expected s g d))
    {p : String × Slot} (mem : p ∈ d.given g) :
    card g [p] p.1 = card g (d.given g) p.1 := by
  obtain ⟨a,r⟩ := p
  simp only [card,SlotBridge.lookup_mem (given_distinct dec ok) mem,List.lookup_cons_self]

end Joint.CastWire
