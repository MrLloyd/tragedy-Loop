import Protagonist.ModuleRoundPortion

/-! 遗言逐当事人的非空定值积。每一个因子贡献一个结果，不丢重数。 -/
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
variable {xs ys rows : List V}
def Single (silver : Bool) (x : V) := ∃ t y, x = .many .seq t [y] ∧ component silver y
def tableOf (xs : List V) := V.many .seq Event.rowT [.many .seq Event.partT xs]

theorem factors (primed : Primed silver snap.now) (run : eval eventLib snap env strata = .ok out) :
    ∃ ys, out = .many .seq Event.rowT ys ∧ ys ≠ [] ∧ ∀ y ∈ ys, Single silver y := by
  obtain ⟨xs,saved,nonempty,all⟩ := primed
  have domain : eval eventLib snap env Event.tracksIndex =
      .ok (.many .seq .nat ((List.range xs.length).map V.n)) :=
    Death.eval_at_un .range (show eval eventLib snap env Event.tracks.size = .ok (.n xs.length)
      from Death.eval_at_un .len (field_now saved))
  obtain ⟨ys,rfl,width⟩ := collect_width (by decide) domain run
  obtain ⟨_,_,_,src,shape,back⟩ := Event.Routes.each_collected run
  cases Except.ok.inj (domain.symm.trans src)
  cases shape
  refine ⟨_,rfl,?_,?_⟩
  · intro none
    rw [none,List.length_nil,List.length_map,List.length_range] at width
    exact nonempty (List.length_eq_zero_iff.mp width.symm)
  intro y mem
  obtain ⟨idx,hidx,_,call⟩ := back y mem
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hidx
  obtain ⟨_,num,step⟩ := Event.Bound.call_result stage_link call
  rw [Casting.v,eval.eq_2] at num
  cases num
  have index : eval stageLib snap (args i) Event.slot = .ok (.n i) := by
    rw [Event.slot,Casting.v,eval.eq_2];rfl
  obtain ⟨k,will,read⟩ := index_of_fixed all saved index (List.mem_range.mp inside)
  exact single_fixed will read step

def combine := flat "旧行" (Casting.v "备选积") Event.rowT
    (collect "本项" (Casting.v "本因子") Event.rowT
      ((Casting.v "旧行").cat (.one .seq (Casting.v "本项"))))
def merge (snap : Snapshot) (env : Row) (v x : V) :=
  eval eventLib snap (("本因子",x)::("备选积",v)::env) combine

theorem one_row {x t} :
    merge snap env (tableOf xs) (.many .seq t [x]) = .ok (tableOf (xs ++ [x])) := by
  unfold merge combine tableOf
  simp only [flat,collect,acc,Casting.v,E.cat,E.empty,E.one,eval.eq_8,eval.eq_5,eval.eq_4,
    eval.eq_2,eval.eq_1,List.foldlM_cons,List.foldlM_nil,List.lookup_cons]
  rfl

theorem from_factors (all : ∀ y ∈ ys, Single silver y)
    (ok : ys.foldlM (merge snap env) (tableOf xs) = .ok out)
    (base : ∀ x ∈ xs, component silver x) :
    ∃ zs, out = tableOf zs ∧ zs.length = xs.length + ys.length ∧ ∀ x ∈ zs, component silver x := by
  induction ys generalizing xs with
  | nil =>
    cases ok
    exact ⟨_,rfl,rfl,base⟩
  | cons y ys ih =>
    obtain ⟨t,x,rfl,one⟩ := all _ List.mem_cons_self
    rw [List.foldlM_cons,one_row] at ok
    have step : ∀ p ∈ xs ++ [x], component silver p := List.forall_mem_append.mpr
      ⟨base,fun _ m => (List.mem_singleton.mp m).symm ▸ one⟩
    obtain ⟨zs,rfl,len,ready⟩ := ih (fun _ m => all _ (List.mem_cons_of_mem _ m)) ok step
    exact ⟨_,rfl,by simp only [List.length_append,List.length_singleton] at len; simp; omega,ready⟩

theorem first_product (ready : Primed silver snap.now)
    (run : eval eventLib snap env (Rule.Joint.product Event.impactT strata) = .ok out) :
    ∃ zs, out = tableOf zs ∧ zs ≠ [] ∧ ∀ x ∈ zs, component silver x := by
  unfold Rule.Joint.product at run
  simp only [eval.eq_8,SlotBridge.bindOK] at run
  obtain ⟨_,read,more⟩ := run
  obtain ⟨ys,rfl,nonempty,all⟩ := factors ready read
  have fold : ys.foldlM (merge snap env) (tableOf []) = .ok out := by
    simp only [E.one,E.empty,eval.eq_4,eval.eq_1] at more
    exact more
  obtain ⟨zs,rfl,len,valid⟩ := from_factors all fold (by simp)
  exact ⟨zs,rfl,by intro none;rw [none] at len;simp at len;exact nonempty (List.length_eq_zero_iff.mp len.symm),valid⟩


end Joint.ModuleSupport.Delta.StartRound
