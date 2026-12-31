import Protagonist.ModuleEventDispatch

/-! 分量路径来自正式公式本身。以下对任意效果谓词同时覆盖目录空行、
    参数列空行和实际分量，为各观察列提供同一次求值的公用反演。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

theorem locate_unique {ds : Library} (keys : (ds.map Formula.key).Nodup)
    (mem : f ∈ ds) : ∃ tail, locate f.key (ds ++ following) = some (f,tail) := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    simp only [List.map,List.nodup_cons] at keys
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,by rw [List.cons_append,locate,if_pos (beq_self_eq_true _)]⟩
    have ne : a.key ≠ f.key := fun h => keys.1 (h.symm ▸ List.mem_map_of_mem m)
    rw [List.cons_append,locate,if_neg (fun h => ne (beq_iff_eq.mp h))]
    exact ih keys.2 m

theorem defined_at (mem : f ∈ Rule.Source.scope) :
    ∃ tail, locate f.key stageLib = some (f,tail) ∧ wrapped f = true := by
  have keys : (Rule.Source.scope.map Formula.key).Nodup := by decide +kernel
  have valid := List.all_eq_true.mp Rule.Source.all_entries _ mem
  simp only [validEntry,Bool.and_eq_true,bne_iff_ne] at valid
  obtain ⟨tail,found⟩ := locate_unique keys mem
  refine ⟨tail,?_,valid.2⟩
  simp only [stageLib,leaves,List.cons_append,List.nil_append,locate,beq_iff_eq,
    if_neg (Ne.symm valid.1.1.1.2),if_neg (Ne.symm valid.1.1.2),if_neg (Ne.symm valid.1.2)]
  exact found

def args (i : Nat) := [("当事序",V.n i)]

def Accepted (P : String → Prop) (snap : Snapshot) (φ : V → Prop) : Prop :=
  ∀ recipe ∈ recipes, ∀ k ∈ recipe.keys, P k →
    ∀ f ∈ recipe.formulae, ∀ tail body i,
      i < (Invariant.items snap.now "eventTracks").length →
      locate f.key stageLib = some (f,tail) →
      f.body = Rule.Joint.optionalEmpty body Event.idle →
      ∀ result, eval tail snap (args i) body = .ok result →
        InPath φ [.each,.right] result

def EmptyOK (φ : V → Prop) :=
  ∀ ⦃lib snap env out⦄, eval lib snap env Event.skip = .ok out →
    InPath φ [.each,.right] out

theorem by_stage (held : Stored P snap.now) (absent : P "")
    (empty : EmptyOK φ) (accepted : Accepted P snap φ)
    (indexOk : i < (Invariant.items snap.now "eventTracks").length)
    (run : eval stageLib snap (args i) Event.atStage.body = .ok out) :
    InPath φ [.each,.right] out := by
  have index : eval stageLib snap (args i) Event.slot = .ok (.n i) := by
    rw [Event.slot,v,eval.eq_2];rfl
  obtain ⟨x,good,read⟩ := ordinal_at held index absent
  rcases route_at (rs := recipes) read run with fall|⟨b,mem,key,f,formula,call⟩
  · exact empty fall
  have part := List.mem_of_getElem? formula
  obtain ⟨tail,link,form⟩ := defined_at (List.mem_flatMap.mpr ⟨_,mem,part⟩)
  obtain ⟨_,arg,exec⟩ := Bound.call_result link call
  cases Except.ok.inj (index.symm.trans arg)
  simp only [wrapped,Bool.and_eq_true,beq_iff_eq] at form
  rw [form.1] at exec
  have h := form.2
  split at h <;> try contradiction
  rename_i name body rest exactBody
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have formulaBody : f.body = Rule.Joint.optionalEmpty body Event.idle := by
    rw [exactBody,h.1.1,sameE_eq h.1.2];rfl
  rw [formulaBody,Rule.Joint.optionalEmpty,eval.eq_7] at exec
  obtain ⟨val,made,test⟩ := ok_bind exec
  rcases Bound.cond_result test with fallback|take
  · exact empty fallback
  rw [v,eval.eq_2] at take
  cases take
  exact accepted _ mem _ key good _ part tail body i indexOk link formulaBody _ made

end Joint.ModuleSupport.Origin.Track
