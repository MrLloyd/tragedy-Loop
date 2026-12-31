import Protagonist.ModuleNoticePair

/-! 授权声明与菜单项使用同一发动卡和序号。公开声明之后紧邻接收人的参数。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta

theorem two_keys {ys : List String}
    (read : Machine.keys "文本" (.many .seq Casting.textT
      (.key "文本" a :: .key "文本" k :: xs)) = .ok ys) :
    ∃ args, ys = a :: k :: args := by
  have same := decode_words read
  cases ys with
  | nil => contradiction
  | cons b rest =>
    cases rest with
    | nil => simp at same
    | cons c z =>
      simp only [List.map_cons,List.cons.injEq,V.key.injEq] at same
      exact ⟨z,by rw [same.1.2,same.2.1.2]⟩

theorem announcement_args {owner input tail}
    (run : eval lib snap env (announcement owner input) = .ok raw)
    (read : AsMessages raw old)
    (used : eval lib snap env input = .ok ((holder key).pair tail)) :
    (∃ args, Message.mk who "友好声明" (key.1 :: toString key.2 :: args) ∈ old) ∧
    ∀ m ∈ old, m.kind = "友好声明" → ∃ args, m.args = key.1 :: toString key.2 :: args := by
  rw [announcement,eval.eq_7,used] at run
  dsimp only [Bind.bind,Except.bind] at run
  rw [E.cat,eval.eq_5] at run
  obtain ⟨_,first,rest⟩ := ok_bind run
  obtain ⟨_,second,join⟩ := ok_bind rest
  rw [Finale.publicMsg,E.one,eval.eq_4] at first
  obtain ⟨obj,pair,one⟩ := ok_bind first
  cases one
  obtain ⟨_,_,head,more,rfl⟩ := Event.Routes.pair_run pair
  obtain ⟨_,_,tag,args,rfl⟩ := Event.Routes.pair_run more
  rw [Deal.seats,eval.eq_1] at head; cases head
  rw [txt,E.key,eval.eq_1] at tag; cases tag
  rw [E.cat,eval.eq_5] at args
  obtain ⟨_,given,rest⟩ := ok_bind args
  simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,eval.eq_5,E.one,E.empty,eval.eq_4,
    eval.eq_1,Deal.text,E.first,E.second,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,Friend.holder,V.pack,arrange,List.cons_append,List.nil_append] at given
  cases given
  obtain ⟨extra,source,joined⟩ := ok_bind rest
  cases extra <;> try contradiction
  rename_i _ _ additional
  cases joined
  rw [Flow.grantOne,E.one,eval.eq_4] at second
  obtain ⟨_,pair,one⟩ := ok_bind second
  cases one
  obtain ⟨_,_,_,more',rfl⟩ := Event.Routes.pair_run pair
  obtain ⟨_,_,tag,_,rfl⟩ := Event.Routes.pair_run more'
  rw [txt,E.key,eval.eq_1] at tag; cases tag
  cases join
  obtain ⟨_,_,_,eq,decoded⟩ := read
  cases eq
  simp only [V.pack,arrange,List.cons_append,List.nil_append] at decoded
  rw [messages,List.mapM_cons] at decoded
  obtain ⟨_,msg,next⟩ := ok_bind decoded
  obtain ⟨_,auth,msg⟩ := ok_bind msg
  cases auth
  obtain ⟨_,words,made⟩ := ok_bind msg
  cases made
  obtain ⟨args,rfl⟩ := two_keys (a:=key.1) (k:=toString key.2) (xs:=additional) words
  obtain ⟨_,again,tail⟩ := ok_bind next
  cases tail
  rw [List.mapM_cons] at again
  obtain ⟨_,privateArgs,next⟩ := ok_bind again
  obtain ⟨_,_,privateArgs⟩ := ok_bind privateArgs
  obtain ⟨_,_,val⟩ := ok_bind privateArgs
  cases val
  rw [List.mapM_nil] at next
  cases next
  refine ⟨⟨args,.head _⟩,?_⟩
  intro m mem kind
  rcases List.mem_cons.mp mem with rfl | last
  · exact ⟨_,rfl⟩
  · rw [List.mem_singleton] at last; subst m; exact False.elim ((by decide : "参数" ≠ "友好声明") kind)


end Joint.ModuleSupport.Notice.Use
