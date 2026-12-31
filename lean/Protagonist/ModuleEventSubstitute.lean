import Protagonist.ModuleEventDebit

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 替死只可能来自同一批的同区从者。只用这条必要条件解释余量为正而人活。 -/
open Rule.Death Rule.Friendly.Evidence
variable {b : FrozenInput} {ps : List V} {z : String}

theorem conjunction {x y : E} (h : eval lib snap env (.bin .and x y) = .ok (.b true)) :
    eval lib snap env y = .ok (.b true) := by
  rw [eval.eq_5] at h
  obtain ⟨x,_,rest⟩ := ok_bind h
  obtain ⟨y,hy,ok⟩ := ok_bind rest
  cases x <;> try contradiction
  cases y <;> try contradiction
  simp [Binary.apply] at ok
  rw [hy,ok.2]

def Adjacent (b : FrozenInput) (ps : List V) :=
  ∀ y ∈ ps, ∃ k z, y = cardV k ∧ (k,z) ∈ b.places ∧ ("从者",z) ∈ b.places

theorem substitute_guard (b : FrozenInput)
    (h : eval lib snap [("行",coord (a,z)),("同区保护",.many .set cardT ps),
       ("保护",b.protection)]
      (.has (E.first (.var "保护")) (.pair servant (E.second (.var "行")))) = .ok (.b true)) :
    ("从者",z) ∈ b.places := by
  rw [E.has,eval.eq_5,E.first,eval.eq_4,eval.eq_2,E.pair,eval.eq_5,servant,E.key,eval.eq_1,
    E.second,eval.eq_4,eval.eq_2] at h
  have yes : (b.places.map coord).contains (coord ("从者",z)) = true :=
    V.b.inj (Except.ok.inj h)
  simpa [coord,cardV,areaV] using (List.contains_iff_mem.mp yes)

theorem substitute_set
    (run : eval lib snap [("保护",b.protection)] substitutions.body = .ok out) :
    ∃ ps, out = .many .set cardT ps ∧ Adjacent b ps := by
  have src : eval lib snap [("保护",b.protection)] (E.first (.var "保护")) =
      .ok (coords b.places) := by rw [E.first,eval.eq_4,eval.eq_2];rfl
  have ini : eval lib snap [("保护",b.protection)] (.empty .set Neighborhood.card) =
      .ok (.many .set cardT []) := by rw [E.empty,eval.eq_1];rfl
  rw [substitutions,eval_at_fold src ini] at run
  refine Agree.accumulates (fun v => ∃ ps, v = .many .set cardT ps ∧ Adjacent b ps)
    ⟨_,rfl,by simp [Adjacent]⟩ run ?_
  rintro _ row x m ⟨ps,rfl,prior⟩ step
  obtain ⟨⟨k,z⟩,hit,rfl⟩ := List.mem_map.mp m
  rcases Rule.Progress.or_cond step with ⟨ok,add⟩|⟨_,stay⟩
  · have co := substitute_guard b (conjunction (conjunction ok))
    rw [E.cat,eval.eq_5,eval.eq_2,E.one,eval.eq_4,E.first,eval.eq_4,eval.eq_2] at add
    have exact_add : x = .many .set cardT (reordered .set (ps ++ [cardV k])) :=
      (Except.ok.inj add).symm
    refine ⟨_,exact_add,?_⟩
    intro y pos
    simp only [reordered,arrange,Space.mem_uniq,List.mem_mergeSort,List.mem_append,
      List.mem_singleton] at pos
    rcases pos with m|eq
    · exact prior _ m
    · exact ⟨k,z,eq,hit,co⟩
  · rw [eval.eq_2] at stay;cases stay
    exact ⟨ps,rfl,prior⟩

theorem redirects {x : V}
    (run : eval lib snap [("重定向",x)] replacementDamage.body = .ok out) :
    ∃ n, out = .n n := by
  rw [replacementDamage,eval.eq_8] at run
  obtain ⟨_,_,tail⟩ := ok_bind run
  split at tail <;> try contradiction
  obtain ⟨_,start,steps⟩ := ok_bind tail
  rw [E.n,eval.eq_1] at start;cases start
  refine Agree.accumulates (fun x => ∃ n, x = .n n) ⟨_,rfl⟩ steps ?_
  rintro _ _ _ _ _ step
  rw [eval.eq_5] at step
  obtain ⟨x,_,rest⟩ := ok_bind step
  obtain ⟨y,_,sum⟩ := ok_bind rest
  cases x <;> try contradiction
  cases y <;> try contradiction
  cases sum
  exact ⟨_,rfl⟩

theorem full_batch (run : eval afterResolve snap [("全批",b.value)] Death.resolve.body = .ok out) :
    ∃ ps n, Adjacent b ps ∧ Verdict b ps n out := by
  rw [Death.resolve,eval.eq_7] at run
  obtain ⟨_,collect,more⟩ := ok_bind run
  have link : locate substitutions.key afterResolve =
      some (substitutions,after afterResolve substitutions.key) := rfl
  obtain ⟨_,arg,sub⟩ := extracted link collect
  rw [E.first,eval.eq_4,eval.eq_2] at arg;cases arg
  obtain ⟨ps,rfl,co⟩ := substitute_set (b:=b) sub
  rw [eval.eq_7] at more
  obtain ⟨_,redirect,next⟩ := ok_bind more
  obtain ⟨_,_,called⟩ := extracted redirect_link redirect
  obtain ⟨n,rfl⟩ := redirects called
  exact ⟨ps,n,co,resolution direct_links next⟩

end Joint.ModuleSupport.Origin.Track
