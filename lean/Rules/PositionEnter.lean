import Rules.PositionMove

namespace Rule.Position
open Casting Deal Deal.Evidence Progress Machine Space.Cost Space.Safety Ledger
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def site (a z : String) := V.pair (.key "卡" a) (.key "区域" z)
def fresh (a z : String) (test : E) :=
  E.cond (both test (no ((v "已经出现").has (card a))))
      (.one .seq ((card a).pair (area z))) (.empty .seq locT)
def extra (a z : String) (xs ys : List V) (permitted : Prop) :=
  ys = [] ∨ (ys = [site a z] ∧ V.key "卡" a ∉ xs ∧ permitted)

theorem piece {lib s env a z test xs out}
    (run : eval lib s (("已经出现",.many .seq cardT xs)::env) (fresh a z test) = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧ extra a z xs ys
      (eval lib s (("已经出现",.many .seq cardT xs)::env) test = .ok (.b true)) := by
  rcases or_cond run with ⟨g,yes⟩|⟨_,no⟩
  · obtain ⟨valid,unused⟩ := checked_both g
    have eq : out = .many .seq locT [site a z] := by
      simp only [E.one,eval.eq_4,E.pair,eval.eq_5,card,area,E.key,eval.eq_1,Pure.pure,Except.pure,
        Bind.bind,Except.bind,Unary.apply,Binary.apply,Except.ok.injEq] at yes
      subst out
      rfl
    refine ⟨_,eq,.inr ⟨rfl,?_,valid⟩⟩
    simpa [v,no,E.has,card,E.key,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,
      need,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,List.contains_iff_mem] using unused
  · rw [E.empty,eval.eq_1] at no
    cases no
    exact ⟨_,rfl,.inl rfl⟩

def enterBody := Progress.after enterLib "G5.新登场"
theorem link : NameLink enterBody := ⟨_,_,rfl,rfl,rfl⟩

theorem roster_seen {c first s env}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (used : eval enterBody (view 0 s) env (seen "转校生") = .ok (.b true)) :
    V.key "卡" "转校生" ∈ Invariant.names s.now := by
  obtain ⟨_,xs,_,_,read,typed⟩ := read_roster init reach
  have same : (view 0 s).now.lookup "roster" = s.now.lookup "roster" :=
    window (t:=seqT castT) (by decide +kernel)
  have h := names_exact link (s:=view 0 s) env (same.trans read) typed
  rw [Invariant.names,Invariant.items,read]
  simpa [seen,E.has,card,E.key,eval.eq_5,h,eval.eq_1,Bind.bind,Except.bind,Binary.apply,
    Pure.pure,Except.pure,List.contains_iff_mem] using used

theorem temp_dead {lib s env}
    (used : eval lib (view 0 s) env ((f "dead").has (card "临时工")) = .ok (.b true)) :
    V.key "卡" "临时工" ∈ Invariant.items s.now "dead" := by
  rw [E.has,eval.eq_5,f,eval.eq_3,readAt,
    window (t:=seqT cardT) (by decide +kernel : grant Round.program.schema 0 .now "dead" = _)] at used
  obtain ⟨val,h,run⟩ := ok_bind used
  rw [Invariant.items,need_hit h] 
  rw [card,E.key,eval.eq_1] at run
  cases val <;> try contradiction
  simpa [Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure,List.contains_iff_mem] using run

theorem entered {c first s ty ys} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (run : eval enterLib (view 0 s) [("_单位",.b true)] (expr "G5.新登场") = .ok (.many .seq ty ys)) :
    ∃ ds ts, ys = ds ++ ts ∧
      extra "转校生" "学校" (Invariant.located s.now) ds (V.key "卡" "转校生" ∈ Invariant.names s.now) ∧
      extra "临时工？" "都市" (Invariant.located s.now) ts (V.key "卡" "临时工" ∈ Invariant.items s.now "dead") := by
  obtain ⟨xs,read,typed⟩ := loc_read init reach
  have keys : eval enterBody (view 0 s) [("_单位",.b true)] (fieldsOf "已现" (f "loc") cardT) =
      .ok (.many .seq cardT (Invariant.located s.now)) := by
    rw [Invariant.located,Invariant.items,read,fieldsOf,collect,ids_map]
    apply flat_rows (encode:=id) (xs:=xs) (a:=locT) (by
      rw [List.map_id]; exact field_now (enter_view.trans read))
    intro x hx prev
    obtain ⟨a,b,rfl,t,_⟩ := typed_pair (typed x hx)
    obtain ⟨_,rfl⟩ := typed_key t
    refine ⟨cardT,?_⟩
    simp only [id,E.one,E.first,Casting.v,eval.eq_4,eval.eq_2]; rfl
  rw [unit_call arrive_link,appear,eval.eq_7] at run
  unfold enterBody at keys
  rw [keys] at run
  obtain ⟨_,val,run⟩ := ok_bind run
  cases val
  rw [E.cat,eval.eq_5] at run
  obtain ⟨_,one,run⟩ := ok_bind run
  obtain ⟨_,two,run⟩ := ok_bind run
  obtain ⟨ds,rfl,left⟩ := piece (a:="转校生") (z:="学校") one
  obtain ⟨ts,rfl,right⟩ := piece (a:="临时工？") (z:="都市") two
  cases run
  refine ⟨ds,ts,rfl,?_,?_⟩
  · rcases left with z|⟨h,abs,ok⟩
    · exact .inl z
    · exact .inr ⟨h,abs,roster_seen init reach
        (checked_each ok _ (List.mem_cons_self ..))⟩
  · rcases right with z|⟨h,abs,ok⟩
    · exact .inl z
    · exact .inr ⟨h,abs,temp_dead ok⟩

end Rule.Position
