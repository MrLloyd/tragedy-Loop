import Protagonist.ModuleRoundMail

namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
  {b c : Bool} {zones : V}


theorem immediately {raw old} (lib : Library) (snap : Snapshot) (env : Row)
    (read : messages raw = .ok old) (lookup : env.lookup "原消息" = some raw)
    (shape : old.filter publicOnly = newMails b c) :
    eval lib snap env (anyOf "消息" (v "原消息") orderTest) = .ok (.b false) := by
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  have rawEval : eval lib snap env (v "原消息") = .ok (.many .seq t xs) := by
    rw [v,eval.eq_2,lookup];rfl
  rw [any_of (by decide) rawEval lastTag (last_tag read),Disclosure.exact_pack read]
  have neg : (old.map Disclosure.pack).any lastTag = false := by
    apply List.any_eq_false.mpr
    intro x m
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
    rcases no_late shape _ h with same|same <;> rw [Disclosure.pack,lastTag,same] <;> decide
  rw [neg]

theorem after_panel (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s)
    (shape : old.filter publicOnly = newMails b c) :
    ∃ first last, ms = first ++ (old ++ last) ∧ Quiet (old ++ last) := by
  have pub := h.publish
  have rawOk := h.decoded
  have dec := h.published
  let snap := restrict program.schema n.node.point post
  change eval _ snap _ History.publish = _ at pub
  rw [History.publish,eval.eq_7] at pub
  obtain ⟨delta,x,p⟩ := ok_bind pub
  rw [eval.eq_7] at p
  obtain ⟨sent,y,read⟩ := ok_bind p
  obtain ⟨_,_,part,tail,left,secret,decLeft,decSec,rfl⟩ := cat_decode read dec
  obtain ⟨_,_,front,body,_,field,_,decBody,rfl⟩ := cat_decode left decLeft
  have quiet := Quiet.append (h.no_panels init prev) (quiet_read (private_silent secret) decSec)
  rw [v,eval.eq_2] at field
  cases field
  have condition := immediately program.library snap [("差分",delta),("原消息",raw)] rawOk rfl shape
  unfold orderTest at condition
  rw [Death.eval_cond condition,if_neg (by decide : false ≠ true)] at y
  have seq : ∃ t xs, raw = .many .seq t xs := by
    cases raw with
    | many k t xs => cases k <;> first | contradiction | exact ⟨_,_,rfl⟩
    | _ => contradiction
  obtain ⟨t,xs,rfl⟩ := seq
  obtain ⟨t',ys,rfl⟩ := delta_seq (delta_eval x)
  simp only [E.cat,eval.eq_5,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
    Bind.bind,Except.bind,Pure.pure,Except.pure] at y
  cases y
  obtain ⟨_,_,_,e,z⟩ := decBody
  cases e
  rw [messages,arrange,List.mapM_append] at z
  obtain ⟨ds,_,z⟩ := ok_bind z
  obtain ⟨_,last,z⟩ := ok_bind z
  cases z
  cases Except.ok.inj (rawOk.symm.trans last)
  exact ⟨front ++ ds,tail,by simp [List.append_assoc],quiet⟩

def grantRead (card : String) (r : Read) := granted card r.msg

theorem read_any (p i xs card) :
    (records p i xs).any (grantRead card) = xs.any (granted card) := by
  induction xs generalizing p i with
  | nil => rfl
  | cons m ms ih =>
    rw [records,List.any_cons,ih];rfl

theorem project_any (h : FromStep s n l ms env mid raw old post wire) (a card : String) :
    (slice s a ms).any (grantRead card) = (col a old).any (granted card) := by
  have test (lines : List Message) :
      (col a lines).any (granted card) = (Action.receipts a lines).any (granted card) := by
    change _ = ((col a lines).filter Action.relevant).any _
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨m,mem,yes⟩
      have kind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1
      exact ⟨_,List.mem_filter.mpr ⟨mem,by rw [Action.relevant,kind];rfl⟩,yes⟩
    · rintro ⟨_,m,p⟩
      exact ⟨_,(List.mem_filter.mp m).1,p⟩
  change (records _ _ (col a ms)).any _ = _
  rw [read_any,test ms,test old,(Action.published h.decoded h.publish h.published a).1]

end Joint.ModuleSupport.Delta.StartRound
