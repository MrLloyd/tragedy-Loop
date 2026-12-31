import Protagonist.ModuleUseReveal

/-! 五种指定揭示的公开名字。只有鉴别员②能选密尸，且该分支只在 HSA
    存在。其余公开名字均属实际 F1.C。 -/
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


open Rule.Ledger
variable {key : Key} {z later ps : V} {mode : String}

def reportersAt : List Key := [("大人物",1),("巫女",2),("教师",2),("鉴别员",2),("教主",2)]

def VictimName (mode : String) (es : List V) (ps : V) :=
  ∃ a tail, ps = .many .seq Casting.textT (word a :: tail) ∧
    (V.key "卡" a ∈ es ∨ mode = "HSA" ∧ word a ∈ Friend.fakeRows.map Invariant.key)

theorem real_victim {es} (first : First es ps) : VictimName mode es ps := by
  obtain ⟨a,tail,h,e⟩ := first
  exact ⟨a,tail,e,.inl h⟩

theorem corpse_source {atZone : E} {x}
    (scope : Ledger.Scope snap.now)
    (game : snap.now.lookup "m" = some (.key "模组" mode))
    (run : eval lib snap env (corpses atZone) = .ok raw) (has : Has x raw) :
    ∃ a, x = word a ∧ (V.key "卡" a ∈ Invariant.entities snap.now ∨
      mode = "HSA" ∧ word a ∈ Friend.fakeRows.map Invariant.key) := by
  obtain ⟨a,rfl,possible⟩ := in_corpse scope run has
  refine ⟨a,rfl,?_⟩
  by_cases ok : mode = "HSA"
  · exact possible.imp_right (fun fake => ⟨ok,fake⟩)
  left
  rw [corpses] at run
  rcases Agree.from_cat run has with ⟨_,real,hit⟩|⟨_,virt,hit⟩
  · rw [Finale.texts,collect] at real
    obtain ⟨q,_,_,_,source,known,item,inside⟩ := unpack real hit
    obtain ⟨_,_,_,old,rfl,sub⟩ := keep_sublist source
    obtain ⟨_,_,_,eq,present⟩ := known
    cases eq
    rw [f,eval.eq_3,readAt] at old
    have entity := scope.dead q (by rw [Invariant.items,need_hit old]; exact sub.subset present)
    obtain ⟨b,_,rfl⟩ := scope.crew.listed _ entity
    have mark := Agree.one_run item inside
    rw [Deal.text,eval.eq_4,v,eval.eq_2] at mark
    cases mark
    exact entity
  rcases Rule.Progress.or_cond virt with ⟨yes,_⟩|⟨_,zero⟩
  · obtain ⟨_,field,code⟩ := Rule.Progress.equal_values yes
    rw [E.key,eval.eq_1] at code
    rw [field_now game] at field
    exact False.elim (ok (V.key.inj (Except.ok.inj (field.trans code.symm))).2)
  rw [Round.args0,E.empty,eval.eq_1] at zero
  cases zero
  obtain ⟨_,_,_,eq,h⟩ := hit
  cases eq; contradiction

def deadEntries := flat "复查区" areas Casting.textT (corpses (v "复查区"))

theorem all_corpses
    (scope : Ledger.Scope snap.now)
    (game : snap.now.lookup "m" = some (.key "模组" mode))
    (run : eval lib snap env (singletonArgs deadEntries) = .ok raw) (seen : Has ps raw) :
    VictimName mode (Invariant.entities snap.now) ps := by
  rw [singletonArgs,collect] at run
  obtain ⟨x,_,_,_,rows,m,item,h⟩ := unpack run seen
  obtain ⟨_,_,_,_,_,_,entry,hit⟩ := unpack rows m
  obtain ⟨a,rfl,valid⟩ := corpse_source scope game entry hit
  have tag := Agree.one_run item h
  simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,Deal.text,v,E.empty,
    eval.eq_2,eval.eq_1,eval.eq_4,eval.eq_5,word] at tag
  exact ⟨a,[],(Except.ok.inj tag).symm,valid⟩

theorem target_cases
    (scope : Ledger.Scope snap.now)
    (game : snap.now.lookup "m" = some (.key "模组" mode))
    (own : From (Invariant.entities snap.now) paramsLib snap env neighbors)
    (other : From (Invariant.entities snap.now) paramsLib snap env others)
    (keyOk : key ∈ reportersAt)
    (run : eval paramsLib snap env (bodyFor key) = .ok raw) (seen : Has ps raw) :
    VictimName mode (Invariant.entities snap.now) ps := by
  have alive : From (Invariant.entities snap.now) paramsLib snap env Deal.live :=
    fun _ _ ev h => in_play ⟨_,_,rfl,rfl,rfl⟩ scope ev h
  simp only [reportersAt,List.mem_cons,List.not_mem_nil,or_false] at keyOk
  rcases keyOk with rfl|rfl|rfl|rfl|rfl
  · have domain : From (Invariant.entities snap.now) paramsLib snap env
        (allExcept (Stock.listAt (get (f "territory") (Deal.area ""))) holderKey.first) :=
      (alive.kept _ _ _).kept _ _ _
    exact real_victim (first_arg scope domain run seen)
  · exact real_victim (first_arg scope own run seen)
  · have domain : From (Invariant.entities snap.now) paramsLib snap env
        (students neighbors) := own.kept _ _ _
    exact real_victim (first_arg scope domain run seen)
  · exact all_corpses scope game run seen
  · have domain : From (Invariant.entities snap.now) paramsLib snap env
        (high others) := other.kept _ _ _
    exact real_victim (first_arg scope domain run seen)

end Joint.ModuleSupport.Notice.Use
