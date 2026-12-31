import Protagonist.ModuleFaceRead

namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

structure Fields (snap : Snapshot) (s : Seed) (g : Input) (d : Digits) : Prop where
  roster : snap.now.lookup "roster" = some (.many .seq castT (d.ns.map (card g (d.given g))))
  mode : snap.now.lookup "m" = some (.key "模组" s.m)
  copy : snap.now.lookup "extra.copy" = some (CastWire.keyField d.ex "copy" "卡")
  target : snap.now.lookup "extra.t" = some (CastWire.keyField d.ex "t" "卡")

theorem collect_eval {α : Type} {encode out : α → V} {lib snap env name u src ty body} {xs : List α}
    (read : eval lib snap env src = .ok (.many .seq u (xs.map encode)))
    (term : ∀ x ∈ xs, ∀ prev, eval lib snap ((name,encode x)::("累计." ++ name,prev)::env) body =
      .ok (out x)) :
    eval lib snap env (collect name src ty body) = .ok (.many .seq ty (xs.map out)) := by
  rw [List.map_eq_flatMap]
  apply flat_rows read
  intro x mem prev
  refine ⟨(out x).ty,?_⟩
  rw [E.one,eval.eq_4,term x mem]
  rfl

theorem Fields.filtered {lib env} (fields : Fields snap s g d)
    (eq : parameter d.ex "copy" = some b) :
    eval lib snap env copying = .ok (.many .seq castT
      ((d.ns.filter (· == b)).map (card g (d.given g)))) := by
  rw [copying,Casting.keep]
  have expand : (d.ns.filter (· == b)).map (card g (d.given g)) =
      d.ns.flatMap (fun n => if n == b then [card g (d.given g) n] else []) := by
    generalize d.ns = ns
    induction ns with
    | nil => rfl
    | cons a as ih => by_cases e : a = b <;> simp [List.filter_cons,e,ih]
  rw [expand]
  apply flat_rows (field_now fields.roster)
  intro a mem prev
  have copy : snap.now.lookup ("extra." ++ "copy") = some (.just (.key "卡" b)) := by
    rw [show "extra." ++ "copy" = "extra.copy" from rfl,fields.copy,CastWire.keyField,eq]
    rfl
  change snap.now.lookup "extra.copy" = _ at copy
  by_cases e : a = b
  · subst a
    refine ⟨(card g (d.given g) b).ty,?_⟩
    simp [E.eq,E.first,v,ex,f,eval,readAt,copy,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,E.one,card]
    <;> rfl
  · refine ⟨castT,?_⟩
    simp [E.eq,E.first,v,ex,f,eval,readAt,copy,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,E.empty,card,e]

def copiedCard (g : Input) (d : Digits) (a : String) :=
  asName a (card g (d.given g) (originalName d a))

theorem Fields.copied {lib env} (h : Cast s g d) (fields : Fields snap s g d) :
    eval lib snap env baseExpr = .ok (.many .seq castT (d.ns.map (copiedCard g d))) := by
  apply collect_eval (field_now fields.roster)
  intro a m prev
  by_cases same : a = "模仿犯"
  · subst a
    obtain ⟨_,_,dec⟩ := h.pos
    obtain ⟨b,mem,eq,_⟩ := h.copy ((CastWire.reordered dec).subset m)
    have first : ∃ xs, d.ns.filter (· == b) = b :: xs := by
      have found : b ∈ d.ns.filter (· == b) := List.mem_filter.mpr (And.intro mem (show (b == b) = true by simp))
      cases e : d.ns.filter (· == b) with
      | nil => rw [e] at found; contradiction
      | cons a as =>
        have h := (List.mem_filter.mp (show a ∈ d.ns.filter (· == b) by simp [e])).2
        exact ⟨as,by rw [beq_iff_eq.mp h]⟩
    obtain ⟨xs,head⟩ := first
    change eval _ _ _ (.cond _ (.pair _ (Casting.get (nth copying) _).second) _) = _
    have got := @Fields.filtered s g d b snap lib
      (("制作卡",card g (d.given g) "模仿犯")::("累计." ++ "制作卡",prev)::env) fields eq
    rw [head] at got
    simp only [eval.eq_6,E.pair,E.second,Casting.get,nth,eval.eq_5,eval.eq_4,got]
    simp [copiedCard,originalName,eq,E.eq,E.first,E.second,E.pair,Casting.card,E.key,Casting.get,
      nth,E.n,v,eval,got,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply,Binary.apply,
      Pure.pure,Except.pure,asName,card]
  · simp [copiedCard,originalName,same,E.eq,E.first,Casting.card,E.key,v,eval,need,List.lookup_cons,
      Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,asName,card]

end Joint.ModuleSupport.Real
