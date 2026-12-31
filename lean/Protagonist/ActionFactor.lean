import Protagonist.ActionRaw

/-! 对实际 G6.暗置消息作单牌及多牌反演。左因子在右因子产生前
    只约束原主、牌面及原编号。未授权席不得借隐藏内容限制右因子。 -/

namespace Joint.Action
open Rule Rule.Machine Rule.Space Rule.Space.Cost

def card (p k : String) (i : Nat) := V.pair (.key "席" p) (.pair (.key "牌" k) (.n i))
def place (z : String) := V.key "位置" z
def play := E.call "G6.暗置消息" Round.played

set_option maxRecDepth 5000 in
theorem play_eq : locate "G6.暗置消息" Round.program.library = some
    (⟨"G6.暗置消息","放置",Deal.playT,Casting.seqT Deal.msgT,Deal.secretMsg⟩,
       Round.program.library.drop 232) := by rfl

set_option maxRecDepth 4000 in
theorem one_play {n : Normal} (s : State) {a b : Ty}
    (binding : n.binding = .separate 1 a b) (noPrep : n.node.effect.pre = [])
    (msg : n.node.effect.messages = play) (p k : String) (i : Nat) (z : String) :
    raw s n [card p k i,place z] =
      .ok [⟨[p],"暗置",[k,toString i,z]⟩] := by
  simp only [raw,binding,bindValues,noPrep,Safety.writesAt,List.mapM_nil,install,msg,
    play,Round.played,eval.eq_9,play_eq,E.pair,eval.eq_5,Casting.v,eval.eq_2,
    List.lookup_cons,need,List.take,List.drop,List.cons_append,List.nil_append,
    Bind.bind,Except.bind,Except.pure,Pure.pure,Binary.apply,beq_self_eq_true,↓reduceIte]
  simp [Deal.secretMsg,Deal.placementOwner,Deal.pairs,Deal.play,Deal.msg,Deal.fields,
    Deal.text,Deal.kindOf,Deal.uniqueCard,Deal.seat,Deal.action,Deal.pos,Casting.get,Casting.nth,
    Casting.collect,Casting.flat,Casting.acc,Casting.v,Casting.txt,E.first,E.second,E.pair,
    E.one,E.empty,E.cat,E.size,E.n,E.key,eval,need,card,place,Bind.bind,
    Except.bind,Except.pure,Pure.pure,Binary.apply,Unary.apply,List.range_succ,V.pack,arrange]
  rfl

set_option maxRecDepth 3000 in
theorem many_play {s : State} {n : Normal} {a b : Ty} {w : Nat}
    (binding : n.binding = .separate (w+1) a b) (noPrep : n.node.effect.pre = [])
    (msg : n.node.effect.messages = play) {p k : String} {i : Nat} {vs ms}
    (h : raw s n (card p k i :: vs) = .ok ms) :
    ∃ args, ms = [⟨[p],"暗置",args⟩] := by
  simp only [raw,binding,bindValues,noPrep,Safety.writesAt,List.mapM_nil,install,msg,
    Bind.bind,Except.bind,Except.pure,Pure.pure,List.cons_append,List.nil_append] at h
  have call := play_eq
  rw [play,eval.eq_9,call] at h
  simp only [Round.played,E.pair,eval.eq_5,Casting.v,eval.eq_2,List.lookup_cons,need,
    List.take_succ_cons,List.drop_succ_cons,Bind.bind,Except.bind,Except.pure,Pure.pure,
    Binary.apply,beq_self_eq_true,show ("右列" == "左列") = false from rfl,
    show ("左列" == "右列") = false from rfl,↓reduceIte] at h
  split at h <;> try contradiction
  rename_i out v
  rw [Deal.secretMsg,E.one,eval.eq_4] at v
  obtain ⟨x,made,one⟩ := ok_bind v
  cases one
  rw [Deal.msg,E.pair,eval.eq_5] at made
  obtain ⟨who,chosen,made⟩ := ok_bind made
  obtain ⟨arg,used,finish⟩ := ok_bind made
  cases finish
  rw [E.pair,eval.eq_5] at used
  obtain ⟨name,key,used⟩ := ok_bind used
  obtain ⟨data,_,finish⟩ := ok_bind used
  cases finish
  simp [Deal.placementOwner,Deal.play,Deal.uniqueCard,Deal.seat,Deal.action,Casting.get,Casting.nth,
    Casting.v,Casting.txt,E.first,E.second,E.pair,E.one,E.n,E.key,eval,need,card,
    Bind.bind,Except.bind,Except.pure,Pure.pure,Binary.apply,Unary.apply] at key chosen
  cases key; cases chosen
  rw [messages,List.mapM_cons] at h
  obtain ⟨q,u,h⟩ := ok_bind h
  obtain ⟨_,tail,h⟩ := ok_bind h
  cases tail; cases h
  obtain ⟨_,ids,z⟩ := ok_bind u
  obtain ⟨args,_,r⟩ := ok_bind z
  cases ids; cases r
  exact ⟨args,rfl⟩

end Joint.Action
