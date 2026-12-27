import Finite.EventCapacity

namespace Rule.Event.Bound
open Casting

private def keepTrack := (acc "余轨").cat
  (.cond (no (empty (v "余轨"))) (one (v "余轨")) (.empty .seq planT))

private theorem no_active (lib : Library) (s : Snapshot) (env : Row)
    (ys : List V) (rows : ∀ y ∈ ys, Fits 0 y) :
    ys.foldlM (fun r x => eval lib s (("余轨",x)::("累计.余轨",r)::env) keepTrack)
      (.many .seq planT []) = .ok (.many .seq planT []) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy := Fits.zero y (rows y (by simp))
    have one_step : eval lib s (("余轨",y)::("累计.余轨",.many .seq planT [])::env)
        keepTrack = .ok (.many .seq planT []) := by
      rw [hy]
      simp [keepTrack,E.cat,acc,no,empty,E.eq,E.size,v,E.n,one,E.one,E.empty,eval,
        planV,List.lookup,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Unary.apply,Binary.apply,V.pack,arrange]
    rw [List.foldlM_cons,one_step]
    exact ih (fun x hx => rows x (List.mem_cons_of_mem _ hx))

theorem no_tail {lib s env value}
    (computed : eval lib s env queue = .ok value) (spent : Within 0 value) :
    eval lib s env tailRecord = .ok (.many .seq textT []) := by
  obtain ⟨ys,rfl,rows⟩ := spent
  have init : eval lib s env (.empty .seq planT) = .ok (.many .seq planT []) := by
    rw [E.empty,eval.eq_1];rfl
  have left : eval lib s env (keep "余轨" queue planT (no (empty (v "余轨")))) =
      .ok (.many .seq planT []) := by
    rw [keep,flat,Death.eval_at_fold computed init]
    exact no_active lib s env ys rows
  rw [tailRecord,collect,flat,eval.eq_8,left,E.empty,eval.eq_1]
  rfl

theorem more_false {s : Snapshot} (lib : Library) (env : Row)
    (none : s.now.lookup "tailSegments" = some (.many .seq textT [])) :
    eval lib s env more = .ok (.b false) := by
  simp [more,no,empty,E.eq,E.size,f,E.n,eval,readAt,none,need,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Unary.apply,Binary.apply]

end Rule.Event.Bound
