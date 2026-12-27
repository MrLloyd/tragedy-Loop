import Rules.ProgressView

namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

structure Crew (r : Row) : Prop where
  unique : (Invariant.names r).Nodup
  hidden : V.key "卡" "临时工？" ∉ Invariant.names r
  listed : ∀ a ∈ Invariant.entities r, ∃ c ∈ characterNames, a = V.key "卡" c
  start : ∀ a role z tail, V.pair a (.pair role (.pair z tail)) ∈ Invariant.items r "roster" →
    (a = V.key "卡" "手下" ∧ z = V.null areaT) ∨
    (a ≠ V.key "卡" "手下" ∧ ∃ k ∈ "远方" :: boardNames, z = V.just (.key "区域" k))

theorem Crew.nodup {r} (h : Crew r) : (Invariant.entities r).Nodup := by
  rw [Invariant.entities]
  split
  · exact List.nodup_cons.mpr ⟨h.hidden,h.unique⟩
  · exact h.unique

def castLib := after checks "F2.角色"

theorem checked_cast {r} (valid : Valid r) :
    eval castLib (validView r) [("_单位",.b true)] castOK = .ok (.b true) :=
  checked_test (k := "F2.角色") (f := "角色约束") valid
    (List.mem_iff_getElem?.mpr ⟨11,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩

def projection := collect "制作卡" roster cardT (v "制作卡").first
def NameLink (lib : Library) := Linked lib "F1.A" "_单位" projection

theorem cast_names : NameLink castLib := ⟨_,_,rfl,rfl,rfl⟩

theorem ids_map (xs : List V) : xs.map Invariant.key = xs.flatMap (fun x => [Invariant.key x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatMap_cons,ih,List.cons_append,List.nil_append]

theorem names_exact {lib s xs} (link : NameLink lib) (env)
    (look : s.now.lookup "roster" = some (.many .seq castT xs)) (typed : Elements xs castT) :
    eval lib s env names = .ok (.many .seq cardT (xs.map Invariant.key)) := by
  change eval lib _ _ (expr "F1.A") = _
  rw [unit_call link,projection,collect,ids_map]
  apply flat_rows (encode:=id) (xs:=xs) (a:=castT)
    (by rw [roster,field_now look,List.map_id])
  intro x h prev
  obtain ⟨a,b,rfl,t,_⟩ := typed_pair (typed x h)
  obtain ⟨c,rfl⟩ := typed_key t
  refine ⟨cardT,?_⟩
  simp only [E.one,E.first,v,eval.eq_4,eval.eq_2]
  rfl

theorem uniq_sublist (xs : List V) : (Space.uniq xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl []
  | cons x xs ih =>
    rw [Space.uniq]
    exact List.Sublist.cons₂ x (List.filter_sublist.trans ih)

theorem by_size {xs : List V} {cmp : V → V → Bool}
    (size : xs.length = (arrange .set cmp xs).length) : xs.Nodup := by
  have p := List.mergeSort_perm xs cmp
  have h := (uniq_sublist _).eq_of_length (size.symm.trans p.length_eq.symm)
  exact p.nodup (h ▸ Space.nodup_uniq _)

theorem distinct_seq {lib s env e t xs}
    (ev : eval lib s env e = .ok (.many .seq t xs))
    (h : eval lib s env (distinctSeq e) = .ok (.b true)) : xs.Nodup := by
  simp only [distinctSeq,E.eq,E.size,eval.eq_5,eval.eq_4,ev,Bind.bind,Except.bind,Unary.apply,
    Binary.apply,V.pack,Except.ok.injEq,V.b.injEq,beq_iff_eq,V.n.injEq] at h
  exact by_size h

theorem excludes_variant {lib s env xs}
    (ev : eval lib s env names = .ok (.many .seq cardT xs))
    (h : eval lib s env (no (seen "临时工？")) = .ok (.b true)) :
    V.key "卡" "临时工？" ∉ xs := by
  simpa [no,seen,card,E.key,E.has,eval.eq_4,eval.eq_5,eval.eq_1,ev,Unary.apply,
    Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] using h

theorem read_roster {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) :
    ∃ r xs, Valid r ∧ (validView r).now.lookup "roster" = some (.many .seq castT xs) ∧
      s.now.lookup "roster" = some (.many .seq castT xs) ∧ Elements xs castT := by
  have full := (Invariant.reachable_layout init reachable).1
  have access : grant Round.program.schema 310 .now "roster" = some (.many .seq castT) :=
    by decide +kernel
  obtain ⟨_,look,ts⟩ := state_read full access
  obtain ⟨xs,rfl,ok⟩ := typed_many ts
  obtain ⟨r,legal,h⟩ := parsed init
  exact ⟨r,xs,h,(immutable_view (k := "roster") (t := seqT castT)
    init legal reachable (by decide) (by decide)).trans look,look,ok⟩

end Rule.Ledger
