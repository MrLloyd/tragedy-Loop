import Protagonist.ModuleRoundMZ
import Protagonist.ModuleNoticeOther

/-! 学者参和附身参可共存，前者及规则名均不可能误读为卡名。
    正式选项产生的附身请求恰为所选生者的一份。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}
variable {xs : List String} {val out : V}


def scholarItems := ["友","不安","密"]
def scholarSet := E.cond hasScholar (klist "文本" scholarItems) (fields [txt ""])
def scholarHead := E.cond hasScholar (fields [Casting.v "学者项"]) args0
def cardsExtra := E.cond (Casting.empty followDeath) (Flow.grantOne args0) followDeath

def ClearNames (args : List V) := ∀ c ∈ characterNames, V.key "文本" c ∉ args

theorem scholar_only {rows : V} (run : eval lib snap env scholarSet = .ok rows) (has : Has val rows) :
    ∀ c ∈ characterNames, V.key "文本" c ≠ val := by
  have all : ∀ c ∈ characterNames, c ∉ "" :: scholarItems := by decide +kernel
  rcases Event.Bound.cond_result run with yes|no
  · rw [klist,eval.eq_1] at yes
    cases yes
    obtain ⟨_,_,_,eq,mem⟩ := has
    cases eq
    obtain ⟨k,inside,rfl⟩ := List.mem_map.mp mem
    exact fun _ m h => all _ m (List.mem_cons_of_mem _ ((V.key.inj h).2.symm ▸ inside))
  · simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.empty,E.one,txt,E.key,eval.eq_5,
      eval.eq_4,eval.eq_1] at no
    cases no
    obtain ⟨_,_,_,eq,mem⟩ := has
    cases eq
    cases List.mem_singleton.mp mem
    exact fun _ m h => all _ m (List.mem_cons.mpr (.inl (V.key.inj h).2))

theorem scholar_names {v : V} (safe : ∀ c ∈ characterNames, V.key "文本" c ≠ v)
    (arg : eval lib snap env (Casting.v "学者项") = .ok v)
    (run : eval lib snap env scholarHead = .ok val) :
    ∃ ty args, val = .many .seq ty args ∧ ClearNames args := by
  rcases Event.Bound.cond_result run with yes|no
  · simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.empty,E.one,eval.eq_5,
      eval.eq_4,eval.eq_1,arg] at yes
    cases yes
    exact ⟨v.ty,[v],by rfl,fun _ m h => safe _ m (List.mem_singleton.mp h)⟩
  · rw [args0,E.empty,eval.eq_1] at no;cases no
    exact ⟨Casting.textT,[],rfl,by simp [ClearNames]⟩

def Chosen (g : Input) (e : Section) (c : Option String) :=
  if mzNeeded g e then ∃ a ∈ candidates e, c = some a else c = none

def Includes (args : List V) (target : Option String) :=
  ∀ c ∈ characterNames, (V.key "文本" c ∈ args ↔ target = some c)

theorem OpenInputs.chosen (h : OpenInputs g e snap xs)
    (run : eval program.library snap env cardsExtra = .ok out) (has : Has val out) :
    ∃ args target, val = .many .seq Casting.textT args ∧ Chosen g e target ∧ Includes args target := by
  rw [cardsExtra,eval_cond h.empty_test] at run
  cases must : mzNeeded g e with
  | false =>
    simp only [must,Bool.not_false,if_true] at run
    have read := Agree.one_run run has
    rw [args0,E.empty,eval.eq_1] at read
    cases read
    exact ⟨[],none,rfl,by simp [Chosen,must],by simp [Includes]⟩
  | true =>
    simp only [must,Bool.not_true,Bool.false_eq_true,if_false,h.follow] at run
    cases run
    obtain ⟨_,_,_,eq,inside⟩ := has
    cases eq
    obtain ⟨k,rule,c,member,rfl⟩ := h.available inside
    refine ⟨_,some c,rfl,by rw [Chosen,if_pos must];exact ⟨_,member,rfl⟩,?_⟩
    intro x mem
    have ne : x ≠ k := fun same => (by decide +kernel : ∀ a ∈ characterNames, a ∉ attachedRules)
      x mem (same.symm ▸ rule)
    simp [ne,Ne.symm ne,eq_comm]


theorem OpenInputs.selection (h : OpenInputs g e snap xs)
    (run : eval program.library snap env startingMenu = .ok out) (has : Has val out) :
    ∃ ty args target, val = .pair (.key "文本" "轮初强制") (.many .seq ty args) ∧
      Chosen g e target ∧ Includes args target := by
  obtain ⟨_,_,_,source,rfl,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,inside⟩ := has
  cases eq
  obtain ⟨scholar,here,_,⟨_,_,_,step⟩,valid⟩ := back _ inside
  have safe := scholar_only source (val := scholar) ⟨_,_,_,rfl,here⟩
  obtain ⟨_,_,_,menu,eq,records⟩ := Event.Routes.each_collected step
  cases eq
  obtain ⟨cell,found,_,made⟩ := records _ valid
  obtain ⟨tail,target,rfl,chosen,includes⟩ := h.chosen menu (val:=cell) ⟨_,_,_,rfl,found⟩
  obtain ⟨_,_,tag,args,combine⟩ := Event.Bound.bin_result made
  rw [txt,E.key,eval.eq_1] at tag;cases tag
  obtain ⟨_,_,head,rest,append⟩ := Event.Bound.bin_result args
  obtain ⟨ty,pre,rfl,clear⟩ := scholar_names safe (by rw [Casting.v,eval.eq_2];rfl) head
  rw [Casting.v,eval.eq_2] at rest;cases rest
  cases append
  cases combine
  refine ⟨ty,pre ++ tail,target,rfl,chosen,?_⟩
  intro c m
  rw [List.mem_append,or_iff_right (clear c m),includes c m]


def offered (target : Option String) (x : String) : List V :=
  if target = some x then [.key "位置" x] else []

def locationsOf (target : Option String) := target.toList.map (V.key "位置")

theorem none_offered (xs : List String) {target : Option String}
    (none : ∀ x ∈ xs, target ≠ some x) : xs.flatMap (offered target) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun x m => if_neg (none x m))

theorem one_offered (unique : xs.Nodup) {c : String} (mem : c ∈ xs) :
    xs.flatMap (offered (some c)) = [.key "位置" c] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨ne,dist⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons]
    by_cases same : c = a
    · subst c
      rw [none_offered xs (by intro x m eq;cases eq;contradiction)]
      simp [offered]
    · rw [ih dist ((List.mem_cons.mp mem).resolve_left same)]
      simp [offered,same]

theorem OpenInputs.request (h : OpenInputs g e snap xs)
    {ty args target} (includes : Includes args target)
    (chosen : Chosen g e target) :
    eval program.library snap
      (("输入",.pair (.key "文本" "轮初强制") (.many .seq ty args))::env)
      pendingHost = .ok (.many .seq placeT (locationsOf target)) := by
  have count : xs.flatMap (offered target) = locationsOf target := by
    unfold Chosen at chosen
    split at chosen
    · obtain ⟨a,entry,rfl⟩ := chosen
      exact one_offered h.distinct (h.same.symm.subset (List.mem_filter.mp entry).1)
    · subst target
      exact none_offered xs (by simp)
  rw [←count]
  apply flat_eval (pack := V.key "卡") (xs:=xs) (by decide) (h.live _)
  intro a m vs
  let ctx := ("附身卡",V.key "卡" a)::("累计." ++ "附身卡",V.many .seq placeT vs)::
    ("输入",V.pair (.key "文本" "轮初强制") (.many .seq ty args))::env
  have arg : eval program.library snap ctx (Casting.v "附身卡") = .ok (.key "卡" a) := by
    rw [Casting.v,eval.eq_2];rfl
  have trigger : eval program.library snap ctx (Flow.x.second.has (Deal.text (Casting.v "附身卡"))) =
      .ok (.b (decide (target = some a))) := by
    rw [E.has,eval.eq_5,E.second,eval.eq_4,Deal.text,eval.eq_4,arg,Flow.x,Casting.v,eval.eq_2]
    change (Except.ok (V.b (args.contains (.key "文本" a))) : Result V) = _
    simp only [Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,includes _ (h.valid a m),decide_eq_true_eq]
  rw [iter,eval_cond trigger,offered]
  by_cases eq : target = some a
  · rw [if_pos (decide_eq_true eq),if_pos eq,Flow.grantOne,E.one,eval.eq_4,
      Ledger.card_value (by decide) arg (h.valid a m)]
    rfl
  · rw [if_neg (by simp [eq]),if_neg eq,E.empty,eval.eq_1];rfl

end Joint.ModuleSupport.Delta.StartRound
