import Protagonist.ModuleEndNonempty

/-! 省写来源时，正式 sourceTypes 对当面进行过滤、取来源、去重。
    同面来源唯一保证每个可取结果都等于语义槽的原来源袋。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace ConditionCard
open Rule.Space
variable {x y w : Slot} {stock : List Slot} {code : Nat}

variable {snap : Snapshot} {lib : Library}
def row := v "条件卡"
def context (g : Input) (d : Digits) (a : String) (ctx : Row) :=
  ("条件卡",CastStage.card g (d.given g) a)::("累计." ++ "条件卡",V.b false)::
    ("槽表",V.many .seq slotT (g.p.slots.map encoded))::ctx

def selected := Casting.keep "槽项" (v "槽表") slotT ((v "槽项").first.eq (Casting.faceOf row))
def projected := collect "来源项" selected (.many .bag sourceT) (v "来源项").second

theorem same_face (x y : Slot) : (Real.pair x == Real.pair y) = (facesOnly x == facesOnly y) := by
  apply Bool.eq_iff_iff.mpr
  cases hx : x.back <;> cases hy : y.back <;> simp [facesOnly,Real.pair,hx,hy]

theorem displayed (look : (d.given g).lookup a = some w) (ctx : Row) :
    eval lib snap (context g d a ctx) (castFace row) = .ok (.just (Real.pair w)) ∧
    eval lib snap (context g d a ctx) (castSources row) =
      .ok (.many .seq sourceT (w.sources.map CastWire.source)) := by
  simp only [castFace,castSources,row,E.first,E.second,v,eval.eq_4,eval.eq_2,context,
    List.lookup_cons,beq_self_eq_true,↓reduceIte,CastStage.card,look]
  exact ⟨rfl,rfl⟩

def same (x y : Slot) := facesOnly y == facesOnly x

theorem selection (look : (d.given g).lookup a = some w) (ctx : Row) :
    eval lib snap (context g d a ctx) projected =
      .ok (.many .seq (.many .bag sourceT) ((g.p.slots.filter (same w)).map bag)) := by
  have table : eval lib snap (context g d a ctx) (v "槽表") =
      .ok (.many .seq slotT (g.p.slots.map encoded)) := by rw [v,eval.eq_2];rfl
  have read : eval lib snap (context g d a ctx) selected =
      .ok (.many .seq slotT ((g.p.slots.filter (same w)).map encoded)) := by
    refine keep_eval (by decide) table ?_ ?_
    · intro x _ vs
      let here := ("槽项",encoded x)::("累计." ++ "槽项",V.many .seq slotT vs)::context g d a ctx
      have face : eval lib snap here (Casting.faceOf row) = .ok (Real.pair w) := by
        simp [Casting.faceOf,common,Casting.get,single,castFace,row,role,E.key,E.pair,E.first,
          E.second,v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,here,context,CastStage.card,look,
          List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,
          Real.pair]
      have item : eval lib snap here (v "槽项").first = .ok (Real.pair x) := by
        rw [E.first,eval.eq_4,v,eval.eq_2];rfl
      unfold iter
      rw [E.eq,Death.eval_at_bin _ item face,same,←same_face]
      rfl
    · intro x m
      cases hy : x.back <;> simp [encoded,Real.pair,hy,bag,V.ty] <;> rfl
  refine collect_eval read ?_
  intro x _ prev
  rw [E.second,eval.eq_4,v,eval.eq_2];rfl

theorem choose_one {vs : List V} {exp : E} {b : V}
    (run : eval lib snap env exp = .ok (.many .seq (.many .bag sourceT) vs))
    (has : b ∈ vs) (only : ∀ z ∈ vs, z = b) :
    eval lib snap env (Casting.get (nth (Casting.unique exp)) (.empty .bag sourceT)) = .ok b := by
  let dedup := arrange .set (fun x y : V => decide ((Lean.toJson x).compress ≤ (Lean.toJson y).compress)) vs
  have present : ∀ z, z ∈ dedup ↔ z ∈ vs := by
    intro z
    simp only [dedup,arrange,mem_uniq,List.mem_mergeSort]
  have live := (present _).mpr has
  have notNil : dedup ≠ [] := fun bad => by rw [bad] at live; contradiction
  obtain ⟨x,xs,eq⟩ := List.exists_cons_of_ne_nil notNil
  have one := only _ ((present _).mp (show x ∈ dedup by rw [eq];simp))
  subst x
  have raw : eval lib snap env (Casting.unique exp) = .ok (.many .seq (.many .bag sourceT) dedup) := by
    rw [Casting.unique,eval.eq_4,eval.eq_4,run];rfl
  rw [Casting.get,nth,eval.eq_5,eval.eq_5,raw,eq,E.n,eval.eq_1,E.empty,eval.eq_1];rfl

theorem inferred (look : (d.given g).lookup a = some w) (ctx : Row)
    (mem : x ∈ g.p.slots) (eq : facesOnly w = facesOnly x)
    (only : ∀ z ∈ g.stock, facesOnly z = facesOnly x → z.sources = x.sources) :
    eval lib snap (context g d a ctx)
      (Casting.get (nth (sourceTypes row)) (.empty .bag sourceT)) = .ok (bag x) := by
  refine choose_one (selection look ctx) (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨mem,beq_iff_eq.mpr eq.symm⟩)) ?_
  intro z member
  obtain ⟨u,seen,rfl⟩ := List.mem_map.mp member
  obtain ⟨actual,yes⟩ := List.mem_filter.mp seen
  rw [bag,only u (List.mem_append_left _ actual) ((beq_iff_eq.mp yes).trans eq)]
  rfl

end ConditionCard

end Joint.ModuleSupport.Delta
