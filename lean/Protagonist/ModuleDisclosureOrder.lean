import Protagonist.ModuleDisclosureFlag

namespace Joint.ModuleSupport.Disclosure
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Space.Cost Rule.Deal.Evidence Origin Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000


theorem ordered_last {raw old args} (lib : Library) (snap : Snapshot) (env : Row)
    (read : messages raw = .ok old) (lookup : env.lookup "原消息" = some raw)
    (shape : old = [reveal args] ∨ ∃ ts, old = [choice ts,reveal args]) :
    eval lib snap env (anyOf "消息" (v "原消息") orderTest) = .ok (.b false) := by
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  have rawEval : eval lib snap env (v "原消息") = .ok (.many .seq t xs) := by
    rw [v,eval.eq_2,lookup];rfl
  rw [any_of (by decide) rawEval lastTag (last_tag read),exact_pack read]
  rcases shape with rfl|⟨ts,rfl⟩ <;> rfl

theorem ordered {s raw old wire ms ns args d}
    (rawOk : messages raw = .ok old)
    (pub : eval Round.program.library s [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok ms)
    (delta : eval deltaLib s unitEnv History.delta = .ok d)
    (change : messages d = .ok [board ns])
    (shape : old = [reveal args] ∨ ∃ ts, old = [choice ts,reveal args]) :
    ∃ tail, Quiet tail ∧ ms = [merged,board ns] ++ old ++ tail := by
  change eval _ _ _ History.publish = _ at pub
  rw [History.publish,eval.eq_7] at pub
  obtain ⟨_,x,p⟩ := ok_bind pub
  cases Except.ok.inj ((delta_eval x).symm.trans delta)
  rw [eval.eq_7] at p
  obtain ⟨_,y,read⟩ := ok_bind p
  obtain ⟨_,_,part,tail,left,secret,decLeft,decSec,rfl⟩ := cat_decode read dec
  obtain ⟨_,_,pre,body,flag,field,decFlag,decBody,rfl⟩ := cat_decode left decLeft
  have q := quiet_read (private_silent secret) decSec
  have condition := ordered_last Round.program.library s [("差分",d),("原消息",raw)] rawOk rfl shape
  unfold orderTest at condition
  rw [Death.eval_cond condition,if_neg (by decide : false ≠ true)] at y
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  obtain ⟨t',ys,rfl⟩ := delta_seq delta
  simp only [E.cat,eval.eq_5,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
    Bind.bind,Except.bind,Pure.pure,Except.pure] at y
  cases y
  have all : board ns :: old = [board ns,reveal args] ∨
      ∃ ts, board ns :: old = [board ns,choice ts,reveal args] := by
    rcases shape with rfl|⟨ts,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩
  have seq : eval Round.program.library s
      [("发布列",.many .seq t' (ys ++ xs)),("差分",.many .seq t' ys),("原消息",.many .seq t xs)]
      (v "发布列") = .ok (.many .seq t' ((board ns :: old).map pack)) := by
    rw [exact_pack change,exact_pack rawOk,v,eval.eq_2];rfl
  have eq := flag_two seq all flag decFlag
  rw [v,eval.eq_2] at field
  cases field
  obtain ⟨_,_,_,e,z⟩ := decBody
  cases e
  rw [messages,arrange,List.mapM_append] at z
  obtain ⟨_,first,z⟩ := ok_bind z
  obtain ⟨_,last,z⟩ := ok_bind z
  cases z
  cases Except.ok.inj (rawOk.symm.trans last)
  cases Except.ok.inj (change.symm.trans first)
  exact ⟨tail,q,by rw [eq];rfl⟩

variable {j : Lean.Json} {root s u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {a : String}
    {args : List String}

theorem gain_order (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (run : execute Round.program s n l = .ok u)
    (shape : old = [reveal args] ∨ ∃ ts, old = [choice ts,reveal args])
    (gain : (Received u a).count "临时工？" "友" = (Received s a).count "临时工？" "友" + 2) :
    ∃ ns tail, Quiet tail ∧ ms = [merged,board ns] ++ old ++ tail := by
  obtain ⟨d,ds,front,last,read,dec,q,r,eq⟩ := h.placement init pre a
  have rd := read
  rw [Rule.Source.actual_view h.node] at rd
  obtain ⟨_,_,_,_,_,_,rfl⟩ := difference (current h init pre) rd dec
  unfold delivered at dec eq
  split at dec
  · rename_i empty
    rw [if_pos empty] at eq
    have same : Received u a = Received s a := by
      unfold Received
      rw [h.recorded run,visible_record]
      change (visible s a ++ col a ms).foldl Panel.step {} = _
      rw [eq,List.foldl_append,List.foldl_append,r.fold,List.foldl_append,q.fold]
      rfl
    rw [same] at gain
    omega
  exact ⟨_,ordered h.decoded h.publish h.published read dec shape⟩

def Single (tail : List Msg) : Prop := ∀ m ∈ tail, m.1 ≠ "揭示"

theorem outside {a tail ns}
    (h : FromStep s n l ms env mid raw old post wire) (seat : a ∈ who)
    (shape : ms = [merged,board ns] ++ old ++ tail) : Single (col a tail) := by
  have z := (Action.published h.decoded h.publish h.published a).1
  change (col a ms).filter Action.relevant = (col a old).filter Action.relevant at z
  rw [shape,col_append,col_append,List.filter_append,List.filter_append] at z
  have hide : (col a [merged, board ns]).filter Action.relevant = [] := by
    simp only [col,project,List.filter_cons,merged,board,List.contains_iff_mem.mpr seat]
    rfl
  rw [hide,List.nil_append] at z
  have rest := List.append_cancel_left (z.trans (List.append_nil _).symm)
  intro m mem eq
  have ok : Action.relevant m = true := by rw [Action.relevant,eq];rfl
  have hit := List.mem_filter.mpr ⟨mem,ok⟩
  rw [rest] at hit
  contradiction

end Joint.ModuleSupport.Disclosure
