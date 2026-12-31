import Protagonist.ModuleAnyOf

/-! 只有原列本身参与 F4 的发布次序判定。含事件的原列一定先于
    同步盘差，连同原列前面的私信也保持原先的顺序。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Deal.Evidence Rule.Event.Evidence Rule.Agree Rule.Space.Cost
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def lastTag : V → Bool
  | .pair _ (.pair (.key _ k) _) => ["C推理","事件","终局"].contains k
  | _ => false

def orderTest := (klist "文本" ["C推理","事件","终局"]).has (v "消息").second.first

theorem last_tag {lib snap env xs t old}
    (read : messages (.many .seq t xs) = .ok old) :
    ∀ x ∈ xs, iter lib snap env "消息" orderTest (.b false) x = .ok (.b (lastTag x)) := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih =>
    rw [messages,List.mapM_cons] at read
    obtain ⟨_,one,rest⟩ := ok_bind read
    obtain ⟨_,more,_⟩ := ok_bind rest
    intro y mem
    rcases List.mem_cons.mp mem with rfl|m
    · split at one <;> try contradiction
      simp only [iter,orderTest,klist,v,E.has,E.second,E.first,eval.eq_1,eval.eq_2,eval.eq_4,
        eval.eq_5,List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,Pure.pure,
        Except.pure,Unary.apply,Binary.apply,lastTag]
      simp [List.contains_iff_mem,eq_comm]
    · exact ih more y m

theorem ordered_first {raw old m} (lib : Library) (snap : Snapshot) (env : Row)
    (read : messages raw = .ok old) (inside : m ∈ old)
    (label : m.kind = "事件") (lookup : env.lookup "原消息" = some raw) :
    eval lib snap env (anyOf "消息" (v "原消息") orderTest) = .ok (.b true) := by
  obtain ⟨a,b,⟨k,t,xs,rfl,mem⟩,_⟩ := message_value read inside
  cases k <;> try contradiction
  have rawEval : eval lib snap env (v "原消息") = .ok (.many .seq t xs) := by
    rw [v,eval.eq_2,lookup];rfl
  rw [any_of (by decide) rawEval lastTag (last_tag read)]
  have last : xs.any lastTag = true := List.any_eq_true.mpr ⟨_,mem,by rw [lastTag,label]; rfl⟩
  rw [last]

theorem no_event_tail {v ms} (ok : Rule.Source.InPath Safe kindPath v) (read : AsMessages v ms) :
    ∀ m ∈ ms, m.kind ≠ "事件" := by
  obtain ⟨_,_,_,rfl,h⟩ := read
  intro m mem
  obtain ⟨_,_,⟨_,_,_,eq,found⟩,_⟩ := message_value h mem
  cases eq
  exact (clean_name ok ⟨_,_,_,rfl,found⟩).1

theorem event_layout {s raw old wire ms m} (inside : m ∈ old) (label : m.kind = "事件")
    (rawOk : messages raw = .ok old)
    (pub : eval Round.program.library s [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok ms) :
    ∃ d ds prefix' tail, eval deltaLib s unitEnv History.delta = .ok d ∧ messages d = .ok ds ∧
      Quiet prefix' ∧ Quiet tail ∧ (∀ m ∈ tail, m.kind ≠ "事件") ∧
      ms = prefix' ++ (old ++ ds) ++ tail := by
  change eval _ _ _ History.publish = _ at pub
  rw [History.publish,eval.eq_7] at pub
  obtain ⟨delta,x,p⟩ := ok_bind pub
  have h := delta_eval x
  rw [eval.eq_7] at p
  obtain ⟨sent,y,read⟩ := ok_bind p
  obtain ⟨_,_,part,tail,left,secret,decLeft,decSec,rfl⟩ := cat_decode read dec
  obtain ⟨_,_,pre,body,flag,field,decFlag,decBody,rfl⟩ := cat_decode left decLeft
  have quiet1 := quiet_decode (flag_silent flag) decFlag
  have quiet2 := quiet_read (private_silent secret) decSec
  rw [v,eval.eq_2] at field
  cases field
  have condition := ordered_first Round.program.library s
    [("差分",delta),("原消息",raw)] rawOk inside label rfl
  unfold orderTest at condition
  rw [Death.eval_cond condition,if_pos rfl] at y
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  obtain ⟨t',ys,rfl⟩ := delta_seq h
  have branch := y
  all_goals
    simp only [E.cat,eval.eq_5,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at branch
    cases branch
    obtain ⟨_,_,_,eq,z⟩ := decBody
    cases eq
    rw [messages,arrange,List.mapM_append] at z
    obtain ⟨a,first,z⟩ := ok_bind z
    obtain ⟨b,last,z⟩ := ok_bind z
    cases z
  · cases Except.ok.inj (rawOk.symm.trans first)
    exact ⟨_,b,pre,tail,h,last,quiet1,quiet2,no_event_tail (private_silent secret) decSec,rfl⟩

open Delta

theorem not_event {a i p r ms} (mem : r ∈ records p i (col a ms))
    (none : ∀ m ∈ ms, m.kind ≠ "事件") : r.kind ≠ "事件" := by
  obtain ⟨_,m,_,eq,rfl⟩ := (records_iff _ _ _ _).mp mem
  have member : m ∈ col a ms := by simp [eq]
  obtain ⟨_,visible,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,msg,rfl⟩ := List.mem_map.mp visible
  exact none _ (List.mem_filter.mp msg).1

theorem FromStep.event_prior {j root s n l ms env mid raw old post wire a u}
    (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s)
    (mem : u ∈ slice s a ms) (kind : u.kind = "事件") : u.prior = Received s a := by
  obtain ⟨m,inside,label,_⟩ := original_event mem kind h
  obtain ⟨_,ds,pre,tail,read,dec,q,_,no,eq⟩ :=
    event_layout inside label h.decoded h.publish h.published
  have fresh : ∀ m ∈ ds, m.kind ≠ "事件" := by
    rw [Rule.Source.actual_view h.node] at read
    obtain ⟨_,_,_,_,_,_,rfl⟩ := difference (current h init reach) read dec
    unfold delivered
    split <;> simp
  have quiet : Quiet (pre ++ old) := q.append (h.no_panels init reach)
  have shape : col a ms = col a (pre ++ old) ++ col a (ds ++ tail) := by
    simp only [eq,col_append,List.append_assoc]
  change u ∈ records (Received s a) _ (col a ms) at mem
  rw [shape,records_append] at mem
  rcases List.mem_append.mp mem with left|right
  · exact quiet_prior (quiet.col _) left
  · exact False.elim (not_event right (List.forall_mem_append.mpr ⟨fresh,no⟩) kind)

end Joint.ModuleSupport.Origin
