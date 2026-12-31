import Protagonist.ModuleLetterLock
import Protagonist.ModuleReadNames

/-! 分配字段与三封私信取同一个输入、同一次 LL.分配结果。
    原消息放在旧侧，发给自己的一个值不代表可以向旁席读取。 -/
namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Casting Rule.Event.Evidence
open Joint.ModuleSupport.Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {j : Lean.Json} {root s t u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {r : Read}

def messageLib := after Round.program.library "LL.字母消息"

def routeTo (seat letter : String) : Message := ⟨[seat],"字母",[letter]⟩

def mailed : List String → List Message
  | [x,y,z] => [routeTo "0" x,routeTo "1" y,routeTo "2" z]
  | _ => []

theorem same_draw {snap choice out}
    (selected : eval Round.program.library snap env (.call "LL.分配" Flow.x) = .ok out)
    (arg : eval Round.program.library snap env Flow.x = .ok choice) :
    eval messageLib snap [("抽取",choice)] (.call "LL.分配" Finale.draw) = .ok out := by
  have first : Linked Round.program.library "LL.分配" "抽取" Finale.drawAssignment :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨d,l,site,name,body⟩ := first
  rw [eval.eq_9,site,arg] at selected
  simp only [Bind.bind,Except.bind,name,body] at selected
  have eq : locate "LL.分配" messageLib = some (d,l) := by
    rw [← site]
    rfl
  rw [eval.eq_9,eq,Finale.draw,v,eval.eq_2]
  change eval l snap [(d.arg,choice)] d.body = _
  rw [name,body]
  exact selected

theorem recipients {snap xs choice}
    (draw : eval messageLib snap [("抽取",choice)] (.call "LL.分配" Finale.draw) = .ok (Texts xs))
    (latin : Latin xs)
    (read : eval messageLib snap [("抽取",choice)] Finale.drawLetters = .ok raw)
    (got : messages raw = .ok old) :
    old = mailed xs := by
  rw [Finale.drawLetters,Death.eval_at_bind draw] at read
  have shape : xs = [] ∨ ∃ a b c, xs = [a,b,c] := by
    rcases latin with h|h
    · exact .inl h
    simp [Finale.orders] at h
    rcases h with h|h|h|h|h|h <;> rw [h] <;> exact .inr ⟨_,_,_,rfl⟩
  rcases shape with rfl | ⟨a,b,c,rfl⟩
  · simp [Texts,Finale.emptyMsgs,v,E.size,E.eq,E.n,eval,need,Bind.bind,Except.bind,Pure.pure,
      Except.pure,Unary.apply,Binary.apply,List.lookup_cons,E.empty] at read
    cases read
    cases got
    rfl
  · have test : eval messageLib snap [("分配",Texts [a,b,c]),("抽取",choice)]
        ((v "分配").size.eq (.n 3)) = .ok (.b true) := by
      simp [v,Texts,E.size,E.eq,E.n,eval,need,List.lookup_cons,Bind.bind,Except.bind,
        Pure.pure,Except.pure,Unary.apply,Binary.apply]
    rw [Death.eval_cond test,if_pos rfl] at read
    simp only [Texts,msg,E.size,E.eq,E.n,E.cat,E.pair,E.one,E.key,txt,seat,nth,Casting.get,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,v,List.lookup_cons,beq_self_eq_true,
      if_true,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,
      List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,
      Option.getD_some,V.pack,arrange,List.cons_append,List.nil_append] at read
    cases read
    cases got
    rfl

theorem emitted {snap out}
    (selected : eval Round.program.library snap env (.call "LL.分配" Flow.x) = .ok out)
    (read : eval Round.program.library snap env (.call "LL.字母消息" Flow.x) = .ok raw)
    (got : messages raw = .ok old) :
    ∃ xs, out = Texts xs ∧ Latin xs ∧ old = mailed xs := by
  obtain ⟨xs,rfl,latin⟩ := letters_write selected
  have link : Linked Round.program.library "LL.字母消息" "抽取" Finale.drawLetters :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨d,l,site,name,body⟩ := link
  rw [eval.eq_9,site] at read
  obtain ⟨choice,arg,rest⟩ := ok_bind read
  change eval l snap [(d.arg,choice)] d.body = _ at rest
  rw [name,body] at rest
  have eq : messageLib = l := by rw [messageLib,after,site];rfl
  rw [← eq] at rest
  exact ⟨xs,rfl,latin,recipients (same_draw selected arg) latin rest got⟩

theorem correct {xs a m} (found : m ∈ mailed xs) (reader : a ∈ m.audience) :
    ∃ k, m.args = [k] ∧ a.toNat?.bind (xs[·]?) = some k := by
  unfold mailed at found
  split at found
  · simp at found
    rcases found with rfl|rfl|rfl <;> simp [routeTo] at reader <;> subst a
    all_goals simp [routeTo,show "0".toNat? = some 0 from decimal_index 0,
      show "1".toNat? = some 1 from decimal_index 1,show "2".toNat? = some 2 from decimal_index 2]
  · contradiction

end Joint.ModuleSupport.Letters
