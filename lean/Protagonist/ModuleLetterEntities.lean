import Protagonist.ModuleCurrent
import Protagonist.ModuleOriginsStart
import Protagonist.ModuleRuleSides
import Protagonist.ModuleAnyOf

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

def mainRole (s : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  (exactScope s g d).current p a (Real.slot g d a)

def keyHope (s : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  mainRole s g d p a == "关键人物" && 0 < p.count a "希"

def off (s : Seed) (g : Input) (d : Digits) (p : Panel) :=
  g.p.y == "LL.R5" && (qualificationNames g.names).any (keyHope s g d p)

theorem present (cast : Real.Cast s g d) (a : String) :
    a ∈ qualificationNames g.names ↔ Real.host a ∈ g.names := by
  by_cases e : a = "临时工？"
  · subst a
    have hidden := cast.hidden
    simp [qualificationNames,Real.host,List.contains_iff_mem]
    split <;> simp_all
  · simp [qualificationNames,Real.host,e]
    split <;> simp [e]

theorem selected (cast : Real.Cast s g d) :
    Origins.Selected (Origins.letters (exactScope s g d) r) ↔ off s g d r.prior = true := by
  unfold Origins.letters Origins.Selected off
  change (∃ t ∈ (if g.p.y != "LL.R5" then [] else
    ((qualificationNames g.names).filter fun a => 0 < r.prior.count a "希").map fun a =>
      (exactScope s g d).atRole r.prior a (· == "关键人物")), t.holds "0" = true) ↔ _
  by_cases y : g.p.y = "LL.R5"
  · simp only [y,bne_self_eq_false,Bool.false_eq_true,if_false,beq_self_eq_true,
      Bool.true_and,List.any_eq_true,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨a,⟨mem,gt⟩,rfl⟩,read⟩
      simp only [Scope.atRole,Scope.slot,cast.read ((present cast a).mp mem),Option.any_some] at read
      exact ⟨a,mem,Bool.and_eq_true_iff.mpr ⟨read,decide_eq_true gt⟩⟩
    · rintro ⟨a,mem,yes⟩
      obtain ⟨hit,gt⟩ := Bool.and_eq_true_iff.mp yes
      refine ⟨_,⟨a,⟨mem,of_decide_eq_true gt⟩,rfl⟩,?_⟩
      simp only [Scope.atRole,Scope.slot,cast.read ((present cast a).mp mem),Option.any_some]
      exact hit
  · simp [y]

theorem entity_read (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (roster : snap.now.lookup "roster" = t.now.lookup "roster")
    (link : Ledger.Friend.ListLink lib) (env : Row) :
    ∃ xs : List String, eval lib snap env entities = .ok (.many .seq cardT (xs.map (V.key "卡"))) ∧
      ∀ a, a ∈ xs ↔ a ∈ qualificationNames g.names := by
  have rows : Ledger.Friend.Roster snap := by
    obtain ⟨_,look,ty⟩ := (Invariant.reachable_layout init.1 reach).1.1 "roster" _ rfl
    obtain ⟨xs,rfl,typed⟩ := typed_many ty
    exact ⟨_,roster.trans look,typed⟩
  have real := Ledger.Friend.at_entities rows link env
  rw [Ledger.Friend.entities_same roster] at real
  have named : Invariant.names t.now = d.ns.map (V.key "卡") := by
    rw [Invariant.names,Invariant.items,configured dec init reach (k:="roster") (by decide)]
    exact List.map_map ..
  have keys : ∃ xs : List String, Invariant.entities t.now = xs.map (V.key "卡") := by
    rw [Invariant.entities,named]
    split
    · exact ⟨"临时工？"::d.ns,rfl⟩
    · exact ⟨d.ns,rfl⟩
  obtain ⟨xs,eq⟩ := keys
  refine ⟨_,by rw [eq] at real; exact real,fun a => ?_⟩
  rw [present (Real.cast dec init),← original_host dec init reach,eq]
  simp

def entry (s : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  V.pair (.key "身份" (mainRole s g d p a)) (.n (p.count a "希"))

theorem hope_read (b : Real.Board s g d w p snap) {name : String}
    (valid : a ∈ characterNames) (k : name = "决战实体" ∨ name = "压制卡")
    (arg : env.lookup name = some (.key "卡" a)) :
    eval lib snap env (Stock.count (v name) "希") = .ok (.n (p.count a "希")) := by
  obtain ⟨xs,lk,_⟩ := b.stock
  rw [b.sync.count a "希" _ lk]
  refine Ledger.total_exact (field_now (b.funds.trans lk)) ?_
  intro x n
  let ctx := ("扣加项",Ledger.row x)::("数",V.n n)::env
  have read : eval lib snap ctx (v name) = .ok (.key "卡" a) := by
    rw [v,eval.eq_2]
    rcases k with rfl|rfl <;> simp [ctx,List.lookup_cons,arg,need] <;> rfl
  have key : eval lib snap ctx (token "希") = .ok (.key "种类" "希") := by rw [token,E.key,eval.eq_1]; rfl
  exact eval_at_bin .pair (Ledger.card_value (by rcases k with rfl|rfl <;> decide +kernel) read valid) key

theorem eligibility (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (b : Real.Board s g d t.now p snap)
    (roster : snap.now.lookup "roster" = t.now.lookup "roster")
    (link : Ledger.Friend.ListLink lib) (env : Row) :
    ∃ xs : List String,
      eval lib snap env Round.eligibilityData = .ok (.many .seq Finale.recordT (xs.map (entry s g d p))) ∧
      ∀ a, a ∈ xs ↔ a ∈ qualificationNames g.names := by
  obtain ⟨xs,read,same⟩ := entity_read dec init reach roster link env
  refine ⟨xs,Real.collect_eval read ?_,same⟩
  intro a mem prev
  let ctx := ("决战实体",V.key "卡" a)::("累计." ++ "决战实体",prev)::env
  have arg : eval lib snap ctx (v "决战实体") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  have found := (present b.cast a).mp ((same a).mp mem)
  have valid := Real.listed dec init found
  exact eval_at_bin .pair (b.current found valid arg) (hope_read b valid (.inl rfl) (env:=ctx) rfl)

def stopTest :=
  both ((v "存续").first.eq (role "关键人物")) (lt (.n 0) (v "存续").second)

theorem check_one (s g d p a lib snap env) :
    iter lib snap env "存续" stopTest (.b false) (entry s g d p a) =
      .ok (.b (keyHope s g d p a)) := by
  let k := mainRole s g d p a
  let ctx := ("存续",entry s g d p a)::("累计.存续",V.b false)::env
  have test : eval lib snap ctx ((v "存续").first.eq (role "关键人物")) =
      .ok (.b (k == "关键人物")) := by
    rw [E.eq,E.first,v,role,E.key,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1]
    change Except.ok (V.b (V.key "身份" k == V.key "身份" "关键人物")) = _
    simp only [Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  have count : eval lib snap ctx (lt (.n 0) (v "存续").second) =
      .ok (.b (decide (0 < p.count a "希"))) := by
    rw [lt,E.n,E.second,v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1]
    rfl
  exact Real.and_eval test count

theorem selected_rules (b : Real.Board s g d w p snap) (lib env) :
    eval lib snap env Casting.selected = .ok (.many .seq ruleT ((g.p.y::g.p.x).map (V.key "规则"))) := by
  rw [Casting.selected,E.cat,E.one,eval.eq_5,eval.eq_4,field_now b.main,field_now b.extra]
  rfl

theorem picked_rule {k : String}
    (sel : eval lib snap env Casting.selected =
      .ok (.many .seq ruleT ((g.p.y::g.p.x).map (V.key "规则")))) :
    eval lib snap env (Casting.selected.has (rule k)) =
      .ok (.b (((g.p.y::g.p.x).map (V.key "规则")).contains (.key "规则" k))) := by
  rw [E.has,eval.eq_5,sel,rule,E.key,eval.eq_1];rfl

theorem suppressed {src} {xs : List String} (cast : Real.Cast s g d)
    (sel : eval lib snap env Casting.selected =
      .ok (.many .seq ruleT ((g.p.y::g.p.x).map (V.key "规则"))))
    (read : eval lib snap env src = .ok (.many .seq Finale.recordT (xs.map (entry s g d p))))
    (same : ∀ a, a ∈ xs ↔ a ∈ qualificationNames g.names) :
    eval lib snap env (Finale.suppressedAt src) = .ok (.b (off s g d p)) := by
  let f : V → Bool := fun x => match x with
    | .pair (.key _ k) (.n n) => k == "关键人物" && decide (0 < n)
    | _ => false
  have inner : eval lib snap env (anyOf "存续" src stopTest) =
      .ok (.b ((xs.map (entry s g d p)).any f)) := by
    refine any_of (name := "存续") (by decide) read f ?_
    intro x m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact check_one s g d p a lib snap env
  have key : (xs.map (entry s g d p)).any f =
      (qualificationNames g.names).any (keyHope s g d p) := by
    rw [List.any_map]
    change xs.any (keyHope s g d p) = _
    exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true,same])
  rw [key] at inner
  have active := picked_rule (k := "LL.R5") (g := g) sel
  rw [(sides_valid cast.legal).main_eval (by decide +kernel)] at active
  exact Real.and_eval active inner

end Joint.ModuleSupport.Letters
