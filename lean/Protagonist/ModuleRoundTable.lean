import Protagonist.ModuleRoundProduct

/-! 固定遗言的原积只含一个选项，无移位冲突且不要求任何席位。
    验证相容过滤和各字段投影后仍保留该整行。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Origin.Track
variable {title key actor note : String} {out : V}

open Rule.Source Rule.Agree
variable {silver : Bool}
variable {xs ys rows : List V} {eInput : E} {ty : Ty}
def content : V → V | .pair _ v => v | v => v

theorem payloads_exact (good : ∀ x ∈ xs, component silver x)
    (read : eval lib snap env eInput = .ok (.many .seq ty xs)) :
    eval lib snap env (Rule.Joint.payloads Event.impactT eInput) =
      .ok (.many .seq Event.impactT (xs.map content)) := by
  refine Real.collect_eval (xs := xs) (encode := id) (by rw [List.map_id];exact read) ?_
  intro x m y
  obtain ⟨_,_,rfl⟩ := good x m
  rw [E.second,eval.eq_4,Casting.v,eval.eq_2]
  rfl

theorem no_moves (good : ∀ x ∈ xs, component silver x)
    (read : eval lib snap env eInput = .ok (.many .seq ty xs)) :
    eval lib snap env (Event.allMoves (Rule.Joint.payloads Event.impactT eInput)) =
      .ok (.many .seq locT []) := by
  unfold Event.allMoves Event.projectAll
  have eq : ([] : List V) = xs.flatMap (fun _ => []) := by simp
  rw [eq]
  apply flat_eval (by decide) (payloads_exact good read)
  intro x mem acc
  obtain ⟨_,⟨_,a,b,c,rfl⟩,rfl⟩ := good _ mem
  simp only [iter,Event.col,Event.afterCols,show List.range 2 = [0,1] from rfl,
    List.foldl_cons,List.foldl_nil,E.first,E.second,eval.eq_4,Casting.v,eval.eq_2]
  rfl

def noConflict := E.call "G2.相容" (Event.allMoves
  (Rule.Joint.payloads Event.impactT (Casting.v "组合")))

theorem open_read (good : ∀ x ∈ xs, component silver x) {acc : V} :
    iter eventLib snap env "组合" noConflict acc (.many .seq Event.partT xs) = .ok (.b true) := by
  have ctx : eval eventLib snap (("组合",.many .seq Event.partT xs)::("累计." ++ "组合",acc)::env)
      (Casting.v "组合") = .ok (.many .seq Event.partT xs) := by rw [Casting.v,eval.eq_2];rfl
  have link : checkLink eventLib := ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨node,tail,found,tag,body⟩ := link
  rw [iter,noConflict,eval.eq_9,no_moves good ctx,found]
  simp only [Bind.bind,Except.bind,found,tag,body,compatible,allOf,eval.eq_8,Casting.v,
    eval.eq_2,List.lookup_cons,E.b,eval.eq_1]
  rfl

theorem unchanged_product (primed : Primed silver snap.now)
    (run : eval eventLib snap env Event.table.body = .ok out) :
    ∃ xs, out = tableOf xs ∧ xs ≠ [] ∧ ∀ x ∈ xs, component silver x := by
  let grid := Rule.Joint.product Event.impactT strata
  change eval _ _ _ (Casting.keep "组合" grid Event.rowT noConflict) = _ at run
  have data : ∃ v, eval eventLib snap env grid = .ok v := by
    rw [Casting.keep,flat,eval.eq_8] at run
    obtain ⟨v,hit,_⟩ := ok_bind run
    exact ⟨v,hit⟩
  obtain ⟨v,hit⟩ := data
  obtain ⟨xs,rfl,alive,valid⟩ := first_product primed hit
  let row := V.many .seq Event.partT xs
  have same : eval eventLib snap env (Casting.keep "组合" grid Event.rowT noConflict) = .ok (tableOf xs) := by
    have kept := keep_eval (pack := id) (xs := [row])
      (test := noConflict) (name := "组合") (f := fun _ => true) (by decide)
      (show eval eventLib snap env grid = .ok (.many .seq Event.rowT ([row].map id)) from hit)
      (fun _ m _ => by cases List.mem_singleton.mp m; exact open_read valid)
      (by intro x m;cases List.mem_singleton.mp m;rfl)
    exact kept
  exact ⟨xs,Except.ok.inj (run.symm.trans same),alive,valid⟩

theorem fixed_table (primed : Primed silver snap.now)
    (run : eval program.library snap env Event.all = .ok out) :
    ∃ xs, out = tableOf xs ∧ xs ≠ [] ∧ ∀ x ∈ xs, component silver x := by
  obtain ⟨_,_,made⟩ := called_value actual_table run
  exact unchanged_product primed made


end Joint.ModuleSupport.Delta.StartRound
