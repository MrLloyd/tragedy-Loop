import Rules.EventSourcePrior
import Rules.EventKeyChoice

namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree Death
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def duskRequests := expr "G9.强制请求"
def duskRows := Joint.payloads Dusk.amountT Dusk.choice
def duskForm := pureDef "G9.强制请求" Death.bagTy (Dusk.requests duskRows)
def duskBody := Event.Evidence.suffix Round.program.library duskForm.key
theorem dusk_resolve : locate duskForm.key Round.program.library = some (duskForm,duskBody) := rfl

theorem rows_unique (lib lib' : Library) (s : Snapshot) (env env' : Row) :
    eval lib s env duskRows = eval lib' s env' duskRows := by
  unfold duskRows Joint.payloads collect
  apply flat_subst
  · rw [Dusk.choice,f,eval.eq_3,eval.eq_3]
  · intro x prev
    simp only [v,E.one,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true]

theorem dusk_pair {s env ids n requests numbersOut}
    (data : Frozen s ids n)
    (req : eval Round.program.library s env duskRequests = .ok requests)
    (src : eval Round.program.library s env dusk = .ok numbersOut) :
    ∃ width, numbersOut = numbers (issued ids n width) ∧
      InPath (generated ids n width) stampPath requests := by
  obtain ⟨x,_,q⟩ := Event.Bound.call_result dusk_resolve req
  obtain ⟨y,_,b⟩ := Event.Bound.call_result dusk_formula src
  let args := [(duskEntry.arg,y)]
  change eval duskRest s args (Dusk.sourceIds duskRows) = _ at b
  obtain ⟨_,_,_,ix,_⟩ := flat_trace b
  rw [eval.eq_4] at ix
  obtain ⟨amount,size,num⟩ := ok_bind ix
  cases amount <;> try contradiction
  rename_i width
  have series : eval duskRest s args (Dusk.sourceIds duskRows) =
      .ok (numbers (issued ids n width)) := issued_exact data "项序" (by decide) size
  refine ⟨width,Except.ok.inj (b.symm.trans series),?_⟩
  let a := [(duskForm.arg,x)]
  have count : eval duskBody s a duskRows.size = .ok (.n width) := by
    rw [E.size,eval.eq_4] at size ⊢
    rw [rows_unique duskBody duskRest s a args];exact size
  have domain : eval duskBody s a (.un .range duskRows.size) =
      .ok (.many .seq .nat ((List.range width).map V.n)) := eval_at_un .range count
  change eval duskBody s a (Dusk.requests duskRows) = _ at q
  intro z mem
  obtain ⟨_,built,m⟩ := cast_mem q mem
  obtain ⟨_,_,_,input,rfl,_,back⟩ := flat_trace built
  cases Except.ok.inj (domain.symm.trans input)
  obtain ⟨_,_,_,eq,h⟩ := m
  cases eq
  obtain ⟨idx,hit,_,⟨_,_,_,run⟩,inPart⟩ := back z h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,_,_,_,eq,items⟩ := Event.Routes.each_collected run
  cases eq
  obtain ⟨_,_,_,pair⟩ := items z inPart
  obtain ⟨_,_,id,_,rfl⟩ := Event.Routes.pair_run pair
  rw [Dusk.freshBase,eval.eq_5,fresh_exact data,v,eval.eq_2] at id
  cases id
  intro u w eq
  cases eq
  exact generates (List.mem_range.mp hi)

end Rule.Source
