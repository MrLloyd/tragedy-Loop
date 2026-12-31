import Protagonist.ModuleUseTrait

/-! 每个有效无视来源从 G7 正式触发式逐项转到实际公开盘。希望在最外层抑制无视。 -/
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


variable {flags : V}

def actorExpr := v "持卡"
def roleExpr := v "所查身份"
def flagExpr := v "基础特性"
def context (a k : String) (flags : V) : Row :=
  [("基础特性",flags),("所查身份",V.key "身份" k),("持卡",V.key "卡" a)]
def tiger := both (roleExpr.eq (role "纸老虎")) (le (.n 2) (Stock.uneasy actorExpr))
def keyGift := both (roleExpr.eq (role "密钥")) (owns "LL.R9")
def forceExpr := someOf [trait flagExpr "必定无视友好",lt (.n 0) (Stock.count actorExpr "绝"),tiger]
def available := someOf [trait flagExpr "无视友好",forceExpr,trait flagExpr "傀儡无视友好",keyGift]
def mayIgnore := both ((Stock.count actorExpr "希").eq (.n 0)) available
def canPuppet := either (owns "AHR.R6") (trait flagExpr "傀儡无视友好")
def ReadFlag (snap : Snapshot) (a k : String) (flags : V) (e : E) :=
  eval Plot.giftLib snap (context a k flags) e = .ok (.b true)

theorem flag_present (yes : ReadFlag snap a k flags (trait flagExpr title))
    (scope : TraitsOf seed.m k flags) : (traits seed.m k).contains title = true := by
  have look : eval Plot.giftLib snap (context a k flags) flagExpr = .ok flags := by
    rw [flagExpr,v,eval.eq_2];rfl
  rw [ReadFlag,trait,E.has,E.key,eval.eq_5,look,eval.eq_1] at yes
  cases flags <;> try contradiction
  exact List.contains_iff_mem.mpr (scope title ⟨_,_,_,rfl,
    List.contains_iff_mem.mp (V.b.inj (Except.ok.inj yes))⟩)

theorem role_flag (yes : ReadFlag snap a k flags (roleExpr.eq (role title))) : k = title := by
  obtain ⟨_,x,y⟩ := Rule.Progress.equal_values yes
  rw [role,E.key,eval.eq_1] at y;cases y
  rw [roleExpr,v,eval.eq_2] at x
  exact (V.key.inj (Except.ok.inj x)).2

theorem actor_read :
    eval Plot.giftLib snap (context a k flags) actorExpr = .ok (.key "卡" a) := by
  rw [actorExpr,v,eval.eq_2];rfl

def compelled (m : String) (p : Panel) (a k : String) :=
  (traits m k).contains "必定无视友好" || 0 < p.count a "绝" ||
    (k == "纸老虎" && 2 ≤ p.uneasy a)

theorem forced_flag (b : Board seed g d r p snap)
    (valid : a ∈ characterNames) (scope : TraitsOf seed.m k flags)
    (yes : ReadFlag snap a k flags forceExpr) : compelled seed.m p a k = true := by
  rw [compelled,Bool.or_eq_true,Bool.or_eq_true]
  rcases Plot.either_bit yes with flag|other
  · exact .inl (.inl (flag_present flag scope))
  rcases Plot.either_bit other with despair|weak
  · have despair_count := b.counter valid (by decide) (actor_read (k:=k) (flags:=flags)) "绝"
    rw [lt,eval.eq_5,E.n,eval.eq_1,despair_count] at despair
    exact .inl (.inr (V.b.inj (Except.ok.inj despair)))
  rcases Plot.either_bit weak with tiger|bad
  · obtain ⟨role,low⟩ := and_yes tiger
    have eq := enough (b.uneasy valid (by decide) (actor_read (k:=k) (flags:=flags))) 2
    exact .inr (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (role_flag role),
      V.b.inj (Except.ok.inj (eq.symm.trans low))⟩)
  · rw [List.foldr_nil,E.b,eval.eq_1] at bad;cases bad

theorem allowed_flag (b : Board seed g d r p snap)
    (valid : a ∈ characterNames) (scope : TraitsOf seed.m k flags)
    (yes : ReadFlag snap a k flags mayIgnore) :
    ((exactScope seed g d).ignores p a k).1 = true := by
  obtain ⟨hope,choice⟩ := and_yes yes
  have free : p.count a "希" = 0 := by
    obtain ⟨_,left,right⟩ := Rule.Progress.equal_values hope
    rw [E.n,eval.eq_1] at right;cases right
    exact V.n.inj (Except.ok.inj ((b.counter valid (by decide)
      (actor_read (k:=k) (flags:=flags)) "希").symm.trans left))
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr free,?_⟩
  rcases Plot.either_bit choice with simple|rest
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl
      (Bool.or_eq_true_iff.mpr (.inl (flag_present simple scope))))))
  rcases Plot.either_bit rest with force|rest
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl
      (Bool.or_eq_true_iff.mpr (.inr (forced_flag b valid scope force))))))
  rcases Plot.either_bit rest with puppet|rest
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (flag_present puppet scope))))
  rcases Plot.either_bit rest with key|bad
  · obtain ⟨top,active⟩ := and_yes key
    rw [b.owns] at active
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (role_flag top),V.b.inj (Except.ok.inj active)⟩))
  · rw [List.foldr_nil,E.b,eval.eq_1] at bad;cases bad

theorem puppet_flag (b : Board seed g d r p snap)
    (valid : a ∈ characterNames) (scope : TraitsOf seed.m k flags)
    (yes : ReadFlag snap a k flags (both mayIgnore canPuppet)) :
    ((exactScope seed g d).ignores p a k).2.2 = true := by
  obtain ⟨base,condition⟩ := and_yes yes
  apply Bool.and_eq_true_iff.mpr
  refine ⟨allowed_flag b valid scope base,Bool.or_eq_true_iff.mpr ?_⟩
  rcases Plot.either_bit condition with conversion|trait
  · rw [b.owns] at conversion
    exact .inr (V.b.inj (Except.ok.inj conversion))
  · exact .inl (flag_present trait scope)

end Joint.ModuleSupport.Notice.Use
