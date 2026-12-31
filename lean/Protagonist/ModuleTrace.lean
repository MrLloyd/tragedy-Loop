import Protagonist.ModuleReadNames

/-! 一席读点沿同一原史的分割。无消息步仍是明确的一条边。
    非空读点可切成前置整步、本步前后缀、后置整步三部分。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

structure Hop (a : String) (s t : State) (rows : List Read) : Prop where
  ran : ∃ n l ms, normalize Round.program s = .ok (some n) ∧ l ∈ n.labels ∧
    execute Round.program s n l = .ok t ∧
    EffectSupport.published s n l.values = .ok ms ∧ rows = slice s a ms

inductive Trace (a : String) (s : State) : State → List Read → Prop where
  | nil : Trace a s s []
  | next {u t xs ys} : Trace a s u xs → Hop a u t ys → Trace a s t (xs ++ ys)

variable {a : String} {root s t u : State} {xs ys : List Read} {r : Read}

theorem Hop.real (h : Hop a s t xs) : ∃ l, step Round.program s l = .ok t := by
  obtain ⟨n,l,_,norm,lab,ran,_⟩ := h.ran
  exact ⟨l,edge_iff.mpr ⟨_,norm,lab,ran⟩⟩

theorem Trace.reach (h : Trace a s t xs) : Reach Round.program s t := by
  induction h with
  | nil => exact .initial
  | next _ e ih =>
    obtain ⟨_,edge⟩ := e.real
    exact .extend ih edge

theorem Trace.after (h : Trace a s t xs) (start : Reach Round.program root s) :
    Reach Round.program root t := by
  induction h with
  | nil => exact start
  | next _ e ih =>
    obtain ⟨_,edge⟩ := e.real
    exact .extend ih edge

theorem Trace.all {j : Lean.Json}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (a : String) :
    Trace a root t (records {} 0 (visible t a)) := by
  induction reach with
  | initial =>
    simp only [visible,(Finale.initial_control init).1,List.flatMap_nil,records]
    exact .nil
  | extend _ edge ih =>
    obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
    obtain ⟨ms,sent,eq⟩ := record_delta ran a
    rw [eq]
    exact .next ih ⟨_,_,_,norm,lab,ran,sent,rfl⟩

theorem Trace.cut {before after : List Read}
    (path : Trace a root t xs) (eq : xs = before ++ r :: after) :
    ∃ s u line more pre tail, Trace a root s line ∧ Hop a s u (pre ++ r :: tail) ∧
      Trace a u t more ∧ before = line ++ pre ∧ after = tail ++ more := by
  induction path generalizing before after with
  | nil => simp at eq
  | @next v w ys zs path hop ih =>
    rcases List.append_eq_append_iff.mp eq with ⟨pre,split,current⟩|⟨rest,split,current⟩
    · subst zs
      exact ⟨_,_,ys,[],pre,after,path,hop,.nil,split,(List.append_nil _).symm⟩
    cases rest with
    | nil =>
      simp only [List.append_nil] at split
      subst ys
      exact ⟨_,_,before,[],[],after,path,current.symm ▸ hop,.nil,(List.append_nil _).symm,
        (List.append_nil _).symm⟩
    | cons x tail =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj current
      obtain ⟨p,q,line,more,pre,rest,first,one,last,left,right⟩ := ih split
      exact ⟨_,_,line,more ++ zs,pre,rest,first,one,.next last hop,left,
        by rw [right];exact List.append_assoc ..⟩

end Joint.ModuleSupport.Delta
