import Protagonist.CastSkill

/-! 反查实际 F2.复制，只有模仿犯可以换来源，取自同一名册与同一附参。 -/
namespace Joint.CastStage
open Rule Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress SlotRelation
open Rule.Casting hiding card
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

theorem origin_collect {l snap env key src ty body xs y}
    (run : eval l snap env (collect key src ty body) = .ok xs) (mem : Has y xs) :
    ∃ rows x prev, eval l snap env src = .ok rows ∧ Has x rows ∧
      eval l snap ((key,x)::("累计." ++ key,prev)::env) body = .ok y := by
  obtain ⟨_,_,_,read,rfl,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,h⟩ := mem
  cases eq
  obtain ⟨x,m,ys,⟨prev,k,t,r⟩,hit⟩ := back _ h
  exact ⟨_,x,prev,read,⟨_,_,_,rfl,m⟩,Agree.one_run r ⟨k,t,ys,rfl,hit⟩⟩

theorem nth_or {l snap env src other y}
    (run : eval l snap env (Casting.get (nth src) other) = .ok y) :
    eval l snap env other = .ok y ∨ ∃ xs, eval l snap env src = .ok xs ∧ Has y xs := by
  rw [Casting.get,eval.eq_5,nth,eval.eq_5,E.n,eval.eq_1] at run
  obtain ⟨_,prior,rest⟩ := ok_bind run
  obtain ⟨xs,read,result⟩ := ok_bind prior
  obtain ⟨_,fallback,res⟩ := ok_bind rest
  cases xs <;> try contradiction
  rename_i k t ys
  cases k <;> try contradiction
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply] at result
  cases lookup : ys[0]? with
  | none =>
    rw [lookup] at result
    cases result
    cases res
    exact .inl fallback
  | some a =>
    rw [lookup] at result
    cases result
    cases res
    exact .inr ⟨_,read,_,_,_,rfl,List.mem_of_getElem? lookup⟩

variable {g : Input} {d : Digits} {snap : Snapshot}

structure Written (snap : Snapshot) (g : Input) (d : Digits) : Prop where
  roster : snap.now.lookup "roster" = some (.many .seq castT (d.ns.map (card g (d.given g))))
  copy : snap.now.lookup "extra.copy" = some (CastWire.keyField d.ex "copy" "卡")
  game : snap.now.lookup "m" = some (.key "模组" "FS")

theorem Written.one {l env rows x} (fixed : Written snap g d)
    (read : eval l snap env Casting.roster = .ok rows) (m : Has x rows) :
    ∃ a, x = card g (d.given g) a := by
  rw [Casting.roster,f,eval.eq_3,readAt,fixed.roster] at read
  cases read
  obtain ⟨_,_,_,eq,mem⟩ := m
  cases eq
  obtain ⟨a,_,e⟩ := List.mem_map.mp mem
  exact ⟨a,e.symm⟩

def asName (a : String) (v : V) :=
  match v with
  | .pair _ y => V.pair (.key "卡" a) y
  | x => x

def copying :=
  Casting.keep "取原卡" roster castT (E.eq (.un .just (v "取原卡").first) (ex "copy"))

theorem Written.copied {l env rows x} (fixed : Written snap g d)
    (read : eval l snap env copying = .ok rows) (m : Has x rows) :
    ∃ b, x = card g (d.given g) b ∧ parameter d.ex "copy" = some b := by
  obtain ⟨_,_,src,onList,yes⟩ := Agree.kept read m
  obtain ⟨b,rfl⟩ := fixed.one src onList
  refine ⟨b,rfl,?_⟩
  obtain ⟨_,left,right⟩ := equal_values yes
  rw [ex,f,eval.eq_3,readAt,show "extra." ++ "copy" = "extra.copy" from rfl,fixed.copy] at right
  cases right
  cases e : parameter d.ex "copy" <;>
    simp [CastWire.keyField,CastWire.vKey,e,E.first,v,eval,card,need,List.lookup_cons,
      Bind.bind,Except.bind,Unary.apply,Pure.pure,Except.pure] at left
  exact congrArg some left.symm

theorem Written.base {l env rows x} (fixed : Written snap g d)
    (read : eval l snap env baseExpr = .ok rows) (m : Has x rows) :
    ∃ a b, x = asName a (card g (d.given g) b) ∧
      (a = b ∨ a = "模仿犯" ∧ parameter d.ex "copy" = some b) := by
  obtain ⟨_,_,prev,src,hit,body⟩ := origin_collect read m
  obtain ⟨a,rfl⟩ := fixed.one src hit
  rcases or_cond body with ⟨cond,yes⟩|⟨_,no⟩
  · have name : a = "模仿犯" := by
      obtain ⟨_,left,right⟩ := equal_values cond
      rw [Casting.card,E.key,eval.eq_1] at right
      cases right
      simpa [v,E.first,eval,card,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply,Pure.pure,Except.pure] using left
    obtain ⟨_,_,first,second,rfl⟩ := Agree.pair_run yes
    simp [v,E.first,eval,card,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply] at first
    cases first
    rw [E.second,eval.eq_4] at second
    obtain ⟨fromCard,read,rest⟩ := ok_bind second
    rcases nth_or read with self|⟨_,copy,found⟩
    · simp [v,eval,need] at self
      cases self
      cases rest
      exact ⟨a,a,rfl,.inl rfl⟩
    obtain ⟨b,rfl,eq⟩ := fixed.copied copy found
    cases rest
    exact ⟨a,b,rfl,.inr ⟨name,eq⟩⟩
  · simp [v,eval,need] at no
    cases no
    exact ⟨a,a,rfl,.inl rfl⟩

end Joint.CastStage
