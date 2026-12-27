import Finite.EventBound

namespace Rule.Event.Bound
open Casting Death Space.Cost

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem bin_result {lib s env op x y out}
    (ok : eval lib s env (.bin op x y) = .ok out) :
    ∃ a b, eval lib s env x = .ok a ∧ eval lib s env y = .ok b ∧ op.apply a b = .ok out := by
  rw [eval.eq_5] at ok
  obtain ⟨a,h,r⟩ := ok_bind ok
  obtain ⟨b,g,e⟩ := ok_bind r
  exact ⟨a,b,h,g,e⟩

theorem one_result {lib s env x out}
    (ok : eval lib s env (one x) = .ok out) :
    ∃ a, eval lib s env x = .ok a ∧ out = .many .seq a.ty [a] := by
  rw [one,E.one,eval.eq_4] at ok
  obtain ⟨a,h,r⟩ := ok_bind ok
  cases r
  exact ⟨a,h,rfl⟩

private def findRow := E.cond ((v "事件段").first.eq (v "索引"))
  (v "事件段").second (v "命中.事件段")

private theorem catalogue_fit {lib : Library} {s : Snapshot} {k : V}
    {rs : List PlanRow} {init out : V} (valid : ∀ x ∈ rs, x ∈ catalogue)
    (bound : Fits capacity init)
    (success : (rs.map directoryRow).foldlM (fun a x => eval lib s
      [("事件段",x),("命中.事件段",a),("索引",k)] findRow) init = .ok out) :
    Fits capacity out := by
  induction rs generalizing init with
  | nil => cases success; exact bound
  | cons x xs ih =>
    rw [List.map_cons,List.foldlM_cons] at success
    obtain ⟨a,h,r⟩ := ok_bind success
    refine ih (fun y hy => valid _ (List.mem_cons_of_mem _ hy)) ?_ r
    rw [findRow] at h
    rcases cond_result h with hit | miss
    · have row : directoryRow x = .pair (codeV x.1) (planV (schedule x)) := by
        simp [directoryRow,planV,schedule,scheduled,List.map_map,Function.comp_def,stageV,codeV]
      rw [row,E.second,eval.eq_4,v,eval.eq_2] at hit
      cases hit
      exact ⟨_,rfl,(budget_of_mem (valid x (by simp))).1,valid_schedule (valid x (by simp))⟩
    · rw [v,eval.eq_2] at miss
      cases miss
      exact bound

private theorem lookup_fit {ds s a out} (xs : List PlanRow) (valid : ∀ x ∈ xs, x ∈ catalogue)
    (result : eval ds s [("索引",a)] (.fold "事件段" "命中.事件段"
        (.lit (.many .seq (.pair eventT planT) (xs.map directoryRow))) noPlan findRow) = .ok out) :
    Fits capacity out := by
  rw [eval.eq_8,eval.eq_1,noPlan,E.empty,eval.eq_1] at result
  exact catalogue_fit (lib := ds) (s := s) (k := a) valid (Fits.empty _) result

theorem plans_fit {lib ds s env k out}
    (address : locate plans.key lib = some (plans,ds))
    (success : eval lib s env (plan k) = .ok out) : Fits capacity out := by
  obtain ⟨a,_,result⟩ := call_result address success
  exact lookup_fit (ds := ds) (s := s) (a := a) catalogue (fun _ h => h) result

theorem direct_fit {lib ds s env out}
    (address : locate plans.key lib = some (plans,ds))
    (success : eval lib s env directPlan = .ok out) : Fits stageCount out := by
  rw [directPlan] at success
  rcases cond_result success with cat | rest
  · simp only [one,E.one,E.pair,missing,event,E.key,E.n,eval] at cat
    cases cat
    exact ⟨_,rfl,begins .emptyEffect,valid_begin .emptyEffect⟩
  rcases cond_result rest with both | row
  · obtain ⟨_,_,left,right,same⟩ := bin_result both
    obtain ⟨xs,rfl,b,hx⟩ := plans_fit address left
    obtain ⟨ys,rfl,c,hy⟩ := plans_fit address right
    refine ⟨xs ++ ys,?_,?_,legal_cat hx hy⟩
    · cases same
      simp only [planV,List.map_append]; rfl
    · rw [cost_cat,stage_cap]; omega
  · exact (plans_fit address row).mono (by rw [stage_cap]; omega)

theorem single {n x} (h : Fits n x) : Within n (.many .seq x.ty [x]) := by
  obtain ⟨xs,rfl,b⟩ := h
  exact ⟨_,rfl,by simpa using (show Fits n (planV xs) from ⟨_,rfl,b⟩)⟩

theorem initial_fit {lib ds s env out}
    (address : locate plans.key lib = some (plans,ds))
    (success : eval lib s env (repeatFor directPlan) = .ok out) : Within stageCount out := by
  rw [repeatFor] at success
  rcases cond_result success with board | cards
  · obtain ⟨_,h,rfl⟩ := one_result board
    exact single (direct_fit address h)
  · obtain ⟨n,_,_,h,result⟩ := bin_result cards
    obtain ⟨xs,rfl,b⟩ := direct_fit address h
    cases n <;> try contradiction
    cases result
    refine ⟨_,rfl,?_⟩
    intro y hy
    have same := (List.mem_replicate.mp hy).2
    exact ⟨_,same,b⟩

theorem called_fit {lib ds s env out}
    (address : locate plans.key lib = some (plans,ds))
    (success : eval lib s env (one (plan calledKey)) = .ok out) : Within stageCount out := by
  obtain ⟨_,h,rfl⟩ := one_result success
  exact single ((plans_fit address h).mono (by rw [stage_cap]; omega))

private def chosenExpr := col 15 (atIndex (v "各项") slot (Impact.data {}))
private def eachExpr := E.call advanceOne.key (track.pair chosenExpr)

theorem progression {lib ds gs rs s env n out input}
    (entry : locate advancing.key lib = some (advancing,ds))
    (unit : locate advanceOne.key ds = some (advanceOne,gs))
    (addr : locate plans.key gs = some (plans,rs))
    (frozen : s.now.lookup "eventTracks" = some input)
    (budget : Within n input)
    (ok : eval lib s env queue = .ok out) : Within (n-1) out := by
  obtain ⟨ys,rfl,cells⟩ := budget
  have get (lib : Library) (env : Row) : eval lib s env tracks = .ok (.many .seq planT ys) := by
    rw [tracks,f,eval,readAt,frozen]; rfl
  obtain ⟨chosen,_,success⟩ := call_result entry ok
  let args := [("各项",chosen)]
  have count : eval ds s args tracks.size = .ok (.n ys.length) :=
    eval_at_un .len (get ds args)
  have ix : eval ds s args tracksIndex =
      .ok (.many .seq .nat ((List.range ys.length).map V.n)) := eval_at_un .range count
  change eval ds s args (collect "当事序" tracksIndex planT eachExpr) = _ at success
  apply collected (by decide : "当事序" ≠ "累计." ++ "当事序") (Fits (n-1)) ix _ success
  intro k hk pre v h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  let args' := [("当事序",V.n i),("累计.当事序",V.many .seq planT pre),("各项",chosen)]
  have small := List.mem_range.mp hi
  have num : eval ds s args' slot = .ok (.n i) := by rw [slot,Casting.v,eval];rfl
  have none : eval ds s args' noPlan = .ok (planV []) := by rw [noPlan,E.empty,eval];rfl
  have at_i : eval ds s args' track = .ok ys[i] := by
    rw [track,index_exact (get _ _) num none]
    simp [List.getElem?_eq_getElem small]
  obtain ⟨xs,hit,upper,valid⟩ := cells _ (List.getElem_mem small)
  rw [hit] at at_i
  obtain ⟨_,pair,result⟩ := call_result unit h
  obtain ⟨_,tag,first,_,build⟩ := bin_result pair
  cases Except.ok.inj (at_i.symm.trans first)
  cases build
  obtain ⟨plan,hplan,b,leg⟩ := advance s xs tag valid addr
  exact ⟨_,Except.ok.inj (result.symm.trans hplan),by omega,leg⟩

end Rule.Event.Bound
