import Protagonist.ModuleEventUnhurt

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 采用实际 G3 联合式的四项防护与请求袋，在同一快照分别计算
    每卡所有直接请求、替死转入、不死和实耗。 -/
open Rule.Death Rule.Friendly.Evidence

structure FrozenInput where
  places : List Death.Coord
  guards : List V
  protectedCards : List V
  immune : List V
  soldier : Bool
  requests : List (Nat × V)

def FrozenInput.protection (b : FrozenInput) : V :=
  .pair (coords b.places) (.pair (.many .set cardT b.protectedCards)
    (.pair (.many .set cardT b.immune) (.pair (.many .bag cardT b.guards) (.b b.soldier))))

def FrozenInput.value (b : FrozenInput) : V :=
  .pair b.protection (.many .bag Death.requestTy (b.requests.map rowOf))

def FrozenInput.damage (b : FrozenInput) (a : String) (t : Nat) :=
  mitigated (b.immune.contains (cardV a)) (b.guards.count (cardV a))
    (hits (.just (cardV a)) b.requests + t)

variable {b : FrozenInput} {batch target extra : E} {amount : Nat}

theorem by_target (links : DamageLinks lib)
    (src : eval lib snap env batch = .ok b.value)
    (name : eval lib snap env target = .ok (cardV a))
    (transfer : eval lib snap env extra = .ok (.n amount))
    (run : eval lib snap env (effectOn batch target extra) = .ok out) :
    out = .pair (.n (b.damage a amount).1) (.n (b.damage a amount).2) := by
  obtain ⟨bit,m,n,t,ds,_,im,guard,arg,cnt,ext,eq⟩ := apply_damage links run
  cases Except.ok.inj (transfer.symm.trans ext)
  obtain ⟨_,_,read,key,rfl⟩ := Agree.pair_run arg
  rw [E.second,eval.eq_4,src] at read; cases read
  rw [eval.eq_4,name] at key; cases key
  have count := tally_exact ds snap (.just (cardV a)) b.requests
  cases Except.ok.inj (cnt.symm.trans count)
  have bit' : eval lib snap env (batch.first.second.second.first.has target) =
      .ok (.b (b.immune.contains (cardV a))) := by
    simp only [E.has,E.first,E.second,eval.eq_5,eval.eq_4,src,name]
    rfl
  cases Except.ok.inj (im.symm.trans bit')
  have guard' : eval lib snap env (.bin .count batch.first.second.second.second.first target) =
      .ok (.n (b.guards.count (cardV a))) := by
    simp only [E.first,E.second,eval.eq_5,eval.eq_4,src,name]
    rfl
  cases Except.ok.inj (guard.symm.trans guard')
  exact eq

def extraAt (a : String) (amount : Nat) := if a == "从者" then amount else 0
def inflicted (b : FrozenInput) (amount : Nat) (a : String) := b.damage a (extraAt a amount)

def accumulator (dead guards : List V) : V :=
  .pair (.many .set cardT dead) (.many .bag cardT guards)

def arguments (b : FrozenInput) (protectedSet : List V) (amount : Nat) : Row :=
  [("转入总量",.n amount),("替死域",.many .set cardT protectedSet),("全批",b.value)]

def calculation := effectOn (.var "全批") (E.first (.var "卡位"))
    (.cond (.eq (E.first (.var "卡位")) servant) (.var "转入总量") (.n 0))

def receipt : E :=
  let actual := E.var "实际"
  let x := E.first (.var "卡位")
  let killed := E.bin .and (.un .not (.has (.var "替死域") x))
    (.bin .lt (.n 0) actual.second)
  let consume := E.un (.cast .bag) (.bin .replicate actual.first x)
  let acc := E.var "两项"
  .pair (.cond killed (.cat acc.first (.one .set x)) acc.first) (.cat acc.second consume)

def process (lib : Library) (snap : Snapshot) (b : FrozenInput) (ps : List V) (amount : Nat)
    (acc row : V) := eval lib snap (("卡位",row)::("两项",acc)::arguments b ps amount)
      (.bind "实际" calculation receipt)

variable {ps dead guards : List V} {z : String} {acc : V}

theorem damage_row (links : DamageLinks lib)
    (run : process lib snap b ps amount acc (coord (a,z)) = .ok out) :
    let d := inflicted b amount a
    eval lib snap (("实际",V.pair (.n d.1) (.n d.2))::("卡位",coord (a,z))::("两项",acc)::
      arguments b ps amount) receipt = .ok out := by
  rw [process,eval.eq_7] at run
  obtain ⟨_,e,body⟩ := ok_bind run
  have transfer : ∀ (tail : Row), tail.lookup "转入总量" = some (.n amount) →
      tail.lookup "卡位" = some (coord (a,z)) →
      eval lib snap tail (.cond (.eq (E.first (.var "卡位")) servant) (.var "转入总量") (.n 0)) =
        .ok (.n (extraAt a amount)) := by
    intro tail t c
    have name : eval lib snap tail (.eq (E.first (.var "卡位")) servant) =
        .ok (.b (a == "从者")) := by
      rw [E.eq,eval.eq_5,E.first,eval.eq_4,eval.eq_2,c,servant,E.key,eval.eq_1]
      simp [need,Bind.bind,Except.bind,Pure.pure,Except.pure,coord,cardV,Unary.apply,Binary.apply]
      exact Bool.eq_iff_iff.mpr (by simp)
    rw [eval_cond name,extraAt]
    split
    · rw [eval.eq_2,t]; rfl
    · rw [E.n,eval.eq_1];rfl
  rw [by_target links (b:=b) (a:=a) (by rw [eval.eq_2];rfl)
    (by rw [E.first,eval.eq_4,eval.eq_2];rfl) (transfer _ rfl rfl) e] at body
  exact body

end Joint.ModuleSupport.Origin.Track
