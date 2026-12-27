import Rules.EventStockLookup

namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Death
set_option maxRecDepth 14000
set_option maxHeartbeats 1050000

structure Scope (r : Row) : Prop where
  crew : Crew r
  single : (Invariant.located r).Nodup
  present : ∀ a ∈ Invariant.located r, a ∈ Invariant.entities r
  dead : ∀ a ∈ Invariant.items r "dead", a ∈ Invariant.entities r
  typed : Elements (Invariant.items r "loc") locT

theorem active_scope {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pos : Invariant.Position s.now) : Scope s.now := by
  refine ⟨reachable_roster init reachable,pos.single,fun a h => (pos.inScope _ h).1,
    fun a h => (pos.inScope _ (pos.gone _ h)).1,?_⟩
  have access : grant Round.program.schema 310 .now "loc" = some (.many .seq locT) :=
    by decide +kernel
  obtain ⟨_,look,t⟩ := state_read (Invariant.reachable_layout init reachable).1 access
  obtain ⟨_,rfl,all⟩ := typed_many t
  rw [Invariant.items,look]; exact all

theorem Scope.same {r q} (h : Scope r)
    (a : q.lookup "roster" = r.lookup "roster")
    (b : q.lookup "loc" = r.lookup "loc")
    (c : q.lookup "dead" = r.lookup "dead") : Scope q := by
  obtain ⟨⟨m,n,o,p⟩,d,e,f,g⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    simp only [Invariant.located,Invariant.entities,Invariant.names,Invariant.items,a,b,c] <;> assumption

theorem shared_fields :
    grant Round.program.schema 310 .now "roster" = some (.many .seq castT) ∧
    grant Round.program.schema 310 .now "loc" = some (.many .seq locT) ∧
    grant Round.program.schema 310 .now "dead" = some (.many .seq cardT) := by decide +kernel

theorem Scope.current {r : Snapshot} (h : Scope r.now) : Scope (Source.view r).now :=
  h.same (visible_lookup shared_fields.1 _) (visible_lookup shared_fields.2.1 _)
    (visible_lookup shared_fields.2.2 _)

theorem location_keys {lib s env t vs}
    (typing : Elements (Invariant.items s.now "loc") locT)
    (run : eval lib s env (fieldsOf "取所在" (f "loc") cardT) = .ok (.many .seq t vs)) :
    vs = Invariant.located s.now := by
  obtain ⟨a,xs,_,read,_,_⟩ := flat_trace run
  rw [f,eval.eq_3,readAt] at read
  have loc : Invariant.items s.now "loc" = xs := by rw [Invariant.items,need_hit read]
  rw [loc] at typing
  have actual : eval lib s env (fieldsOf "取所在" (f "loc") cardT) =
      .ok (.many .seq cardT (xs.map Invariant.key)) := by
    rw [fieldsOf,collect,ids_map]
    apply flat_rows (encode:=id) (xs:=xs) (a:=a)
      (by rw [f,eval.eq_3,List.map_id];exact read)
    intro x hx prev
    obtain ⟨v,w,rfl,t,_⟩ := typed_pair (typing x hx)
    obtain ⟨_,rfl⟩ := typed_key t
    refine ⟨cardT,?_⟩
    simp only [id,E.one,E.first,Casting.v,eval.eq_4,eval.eq_2]; rfl
  rw [actual] at run
  cases run
  rw [Invariant.located,loc]

private theorem only_kept {lib s env name t test out} {xs zs : List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat (.cond test (.one .seq (v name)) (.empty .seq t))))
      (.many .seq t zs) = .ok out) :
    ∃ ys, out = .many .seq t (zs ++ ys) ∧ ys.Sublist xs := by
  induction xs generalizing zs with
  | nil => cases run;exact ⟨[],by simp,List.Sublist.refl []⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := ok_bind run
    rw [E.cat,eval.eq_5] at step
    obtain ⟨_,prev,h⟩ := ok_bind step
    rw [read_acc] at prev
    cases prev
    obtain ⟨_,one,e⟩ := ok_bind h
    rcases Event.Bound.cond_result one with yes|no
    · simp [E.one,v,eval.eq_4,eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at yes
      cases yes
      cases e
      obtain ⟨ys,eq,sub⟩ := ih (zs := zs ++ [x]) tail
      exact ⟨x::ys,by simpa using eq,sub.cons₂ _⟩
    · rw [E.empty,eval.eq_1] at no
      cases no
      cases e
      obtain ⟨ys,eq,sub⟩ := ih (zs := zs ++ []) tail
      exact ⟨ys,by simpa using eq,sub.cons _⟩

theorem keep_sublist {lib s env name t test src out}
    (run : eval lib s env (keep name src t test) = .ok out) :
    ∃ a xs ys, eval lib s env src = .ok (.many .seq a xs) ∧ out = .many .seq t ys ∧ ys.Sublist xs := by
  rw [keep,flat,eval.eq_8] at run
  obtain ⟨_,source,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  obtain ⟨ys,eq,sub⟩ := only_kept (zs:=[]) rest
  exact ⟨_,_,ys,source,eq,sub⟩

def LiveLink (lib : Library) := Linked lib "G5.生者" "_单位" liveExpr

theorem living {lib s env out} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env live = .ok out) :
    ∃ xs, out = .many .seq cardT xs ∧ xs.Nodup ∧ ∀ a ∈ xs, a ∈ Invariant.entities s.now := by
  rw [live,unit_call link] at run
  obtain ⟨_,_,xs,src,rfl,sub⟩ := keep_sublist run
  rw [location_keys ready.typed src] at sub
  exact ⟨xs,rfl,sub.nodup ready.single,fun a h => ready.present _ (sub.subset h)⟩

theorem in_play {lib s env out a} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env live = .ok out) (m : Has a out) : a ∈ Invariant.entities s.now := by
  obtain ⟨_,rfl,_,all⟩ := living link ready run
  obtain ⟨_,_,_,eq,seen⟩ := m
  cases eq
  exact all _ seen

end Rule.Ledger
