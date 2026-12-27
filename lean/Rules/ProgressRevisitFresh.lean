import Rules.ProgressRevisitRecord
import Rules.ProgressPayment

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


theorem missing_each {lib s env name test start} {xs : List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      (either (acc name) test)) start = .ok (.b false)) :
    start = .b false ∧ ∀ x ∈ xs,
      eval lib s ((name,x)::("累计." ++ name,.b false)::env) test = .ok (.b false) := by
  induction xs generalizing start with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    obtain ⟨rfl,after⟩ := ih rest
    obtain ⟨flag,value⟩ := Rule.Progress.cond_bit step
    rw [Rule.Progress.read_acc] at value
    cases value
    rw [either,Death.eval_cond Rule.Progress.read_acc] at step
    cases flag
    · exact ⟨rfl,fun y m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ step) (after y)⟩
    · rw [if_pos rfl,E.b,eval.eq_1] at step
      cases step

theorem unused_each {lib s env name k test}
    (run : eval lib s env (no (anyOf name (f k) test)) = .ok (.b true)) :
    ∀ x ∈ Invariant.items s.now k,
      eval lib s ((name,x)::("累计." ++ name,.b false)::env) test = .ok (.b false) := by
  have bad := unnot run
  rw [anyOf,eval.eq_8] at bad
  obtain ⟨_,input,fold⟩ := ok_bind bad
  split at fold <;> try contradiction
  rw [f,eval.eq_3,readAt] at input
  rw [Invariant.items,need_hit input]
  obtain ⟨_,_,tail⟩ := ok_bind fold
  exact (missing_each tail).2

def scope (key : V) (env : Row) := ("曾用",key)::("累计.曾用",V.b false)::env
def was := v "曾用"

theorem from_permission {lib s env p allowInner a key loop day phase}
    (rl : s.now.lookup "loop" = some loop)
    (rd : s.now.lookup "day" = some day)
    (rp : s.now.lookup "phase" = some phase)
    (request : eval lib s env userVar = .ok (.pair p allowInner))
    (chosen : eval lib s env keyVar = .ok key)
    (grant : eval lib s env (usable userVar.first keyVar a) = .ok (.b true)) :
    (stampOf s.now).pair (p.pair key) ∉ Invariant.items s.now "friendUses" := by
  intro seen
  have allowed := unused_each grant _ seen
  let entry := (stampOf s.now).pair (p.pair key)
  have k : eval lib s (scope entry env) keyVar = .ok key := by
    simpa only [scope,keyVar,idxVar,actorVar,inc,E.n,E.pair,v,eval.eq_1,eval.eq_2,
      eval.eq_5,List.lookup_cons] using chosen
  have who : eval lib s (scope entry env) userVar.first = .ok p := by
    have source : eval lib s (scope entry env) userVar = .ok (.pair p allowInner) := by
      simpa only [scope,userVar,v,eval.eq_2,List.lookup_cons] using request
    rw [E.first,eval.eq_4,source];rfl
  have first : eval lib s (scope entry env) was.first = .ok (stampOf s.now) := by
    rw [was,E.first,eval.eq_4,v,eval.eq_2];rfl
  have found : eval lib s (scope entry env) (was.second.second.eq keyVar) = .ok (.b true) := by
    rw [E.eq,eval.eq_5,k]
    simp [scope,entry,was,E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,
      Bind.bind,Except.bind,Binary.apply,Unary.apply,Pure.pure,Except.pure]
  change eval lib s (scope entry env) (both (was.second.second.eq keyVar) _) = .ok (.b false) at allowed
  rw [both,Death.eval_cond found,if_pos rfl] at allowed
  change eval lib s (scope entry env) (.cond a (was.first.first.eq (f "loop"))
    (both (was.first.eq stamp) (was.second.first.eq userVar.first))) = .ok (.b false) at allowed
  obtain ⟨flag,_,rest⟩ := Log.cond_value allowed
  have atLoop : eval lib s (scope entry env) was.first.first = .ok (fieldAt s.now "loop") := by
    rw [E.first,eval.eq_4,first];rfl
  cases flag
  · have owner : eval lib s (scope entry env) was.second.first = .ok p := by
      rw [was,E.first,eval.eq_4,E.second,eval.eq_4,v,eval.eq_2];rfl
    rw [if_neg (by decide)] at rest
    simp only [both,E.eq,eval.eq_6,eval.eq_5,first,owner,who,stamp,E.pair,field_now rl,field_now rd,
      field_now rp,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,stampOf,fieldAt,rl,rd,rp,
      Option.getD_some,beq_self_eq_true,if_true] at rest
    cases rest
  · rw [if_pos rfl,E.eq,eval.eq_5,atLoop,field_now rl] at rest
    simp [fieldAt,rl,Bind.bind,Except.bind,Binary.apply] at rest

end Rule.Friendly.Evidence.Gift
