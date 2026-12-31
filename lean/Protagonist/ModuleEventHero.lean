import Protagonist.ModuleEventAreaDebit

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

/-! 事件尾 41→42 只提交空袋或主人公损失。它不产生角色死亡或耗护。 -/
open Rule.Death Rule.Ledger Delta
variable {j : Lean.Json}

def stageRequest := E.cond Round.extraFailure (Death.loss Stock.nowId) Death.empty
def heroStep := Round.heroCommit "事件尾提交" 42 "事件尾完成"
def towardHero (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump key => key != "事件尾提交" || Source.has n "deathRequests" stageRequest
  | _ => true

theorem reaches_hero : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun x => towardHero n (target x.2))) = true := by decide +kernel

theorem hero_node (mem : n.node ∈ Round.program.nodes) (pt : n.node.point = 42) :
    n.node = heroStep := by
  have rows : Round.program.nodes.filter (·.point == 42) = [heroStep] := rfl
  have inRows : n.node ∈ Round.program.nodes.filter (·.point == 42) := List.mem_filter.mpr (And.intro mem (beq_iff_eq.mpr pt))
  rw [rows,List.mem_singleton] at inRows
  exact inRows

theorem no_person (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt "事件尾提交") :
    ∃ bag, (Source.view (snapshot t)).now.lookup "deathRequests" = some bag ∧ NoPerson bag := by
  obtain ⟨bag,get,typed⟩ := (Invariant.reachable_layout init reach).1.1 "deathRequests" _ rfl
  change t.now.lookup "deathRequests" = some bag at get
  refine ⟨bag,(visible_lookup (t:=Death.bagTy) (by rfl) _).trans get,?_⟩
  cases reach with
  | initial =>
    have bad := same_pc ((Finale.initial_control init).2.symm.trans pc)
    contradiction
  | extend path edge =>
    obtain ⟨_,_,_,_,jump⟩ := transit Invariant.installed_verify init path edge
    have ok := List.all_eq_true.mp reaches_hero _ jump.mem
    have valid := List.all_eq_true.mp ok _ jump.entry
    rw [jump.jump pc,towardHero,bne_self_eq_false,Bool.false_or] at valid
    obtain ⟨_,_,_,_,_,run,saved⟩ := commit_lookup jump.run jump.bound (containsWrite_mem valid)
    rw [get] at saved;cases saved
    rcases Rule.Progress.or_cond run with ⟨_,hero⟩|⟨_,empty⟩
    · rw [Death.loss,E.one,eval.eq_4] at hero
      obtain ⟨_,pair,single⟩ := ok_bind hero
      obtain ⟨_,_,_,null,rfl⟩ := Agree.pair_run pair
      rw [eval.eq_1] at null;cases null;cases single
      obtain ⟨_,eq,each⟩ := typed_many typed
      rw [← (V.many.inj eq).2.2] at each
      obtain ⟨_,_,eq,num,_⟩ := typed_pair (each _ List.mem_cons_self)
      cases eq
      obtain ⟨i,rfl⟩ := typed_nat num
      exact ⟨[(i,.null cardT)],rfl,by intro x; simp [Death.hits,List.count_cons]⟩
    · rw [Death.empty,E.empty,eval.eq_1] at empty
      cases empty
      exact ⟨[],rfl,by intro x; rfl⟩

theorem zero_cost {xs : List Ledger.Count} {hero : V} (old : snap.now.lookup "tokens" = some (Ledger.cells xs))
    (good : ∀ q ∈ xs, 0 < q.2)
    (unpaid : snap.now.lookup "frozenDeath" =
      some (.pair (.many .set cardT []) (.pair (.many .bag cardT []) hero)))
    (run : eval lib snap env Death.minusGuards = .ok out) :
    out = Ledger.cells xs := by
  have empty : eval lib snap env (collect "耗护卡" (.un (.cast .seq) Death.frozen.second.first)
    (.pair placeT tokenT) ((fromCard (v "耗护卡")).pair (token "护"))) =
      .ok (.many .seq Stock.countKeyT []) := by
    rw [collect,flat,eval.eq_8,eval.eq_4,E.first,eval.eq_4,E.second,eval.eq_4,Death.frozen,
      field_now unpaid,E.empty,eval.eq_1]
    rfl
  rw [minusGuards,eval_at_bind empty] at run
  have result : eval lib snap (("已耗",.many .seq Stock.countKeyT [])::env)
      (flat "护卫格" (f "tokens") countT minusRow) = .ok (Ledger.cells (xs.flatMap (less []))) := by
    rw [Ledger.cells,List.map_flatMap]
    unfold Ledger.cells at old
    apply Deal.Evidence.flat_rows (Deal.Evidence.field_now old)
    intro x _ prev
    exact ⟨countT,minus_row_exact lib snap env x [] (.many .seq countT prev)⟩
  have plain : xs.flatMap (less []) = xs := by
    clear old run result
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have pos := good x List.mem_cons_self
      simp [List.flatMap_cons,ih (fun _ h => good _ (List.mem_cons_of_mem _ h)),less,remaining,pos]
  rw [plain] at result
  exact Except.ok.inj (run.symm.trans result)

theorem hero_impact (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms) (pt : n.node.point = 42) :
    u.now.lookup "tokens" = t.now.lookup "tokens" ∧
    Invariant.items u.now "dead" ⊆ Invariant.items t.now "dead" := by
  obtain ⟨_,_,_,tr⟩ := act.transit init reach
  have node := hero_node tr.mem pt
  obtain ⟨bag,look,no⟩ := no_person init reach (by rw [tr.pc,node];rfl)
  obtain ⟨_,mid,_,_,_,_,h⟩ := from_step init reach act.norm act.lab act.sent
  obtain ⟨_,run,saved⟩ := h.pre_read (k:="frozenDeath") (x:=Casting.expr "G3.冻结死亡")
    (by rw [node];decide +kernel)
  have safe := unhurt_given no look run
  have frozen : (Source.view mid).now.lookup "frozenDeath" = _ :=
    (visible_lookup (t:=Death.changesTy) (by rfl) _).trans saved
  constructor
  · obtain ⟨_,read,good⟩ := Ledger.reachable_stock init reach
    have old := (visible_lookup tokenAccess.1 mid.now).trans
      ((h.frame (k:="tokens") (by rw [node];decide +kernel)).trans read)
    obtain ⟨_,bill,eq⟩ := Delta.patch_at h act.ran (k:="tokens") (x:=Casting.expr "G3.护余")
      (containsWrite_mem (by rw [node];decide +kernel))
    obtain ⟨_,_,body⟩ := Friendly.Evidence.extracted Ledger.ward_link bill
    obtain ⟨hero,rfl⟩ := safe
    rw [zero_cost (snap:=Source.view mid) old (fun x m => (good.domain x m).2.1) frozen body] at eq
    exact eq.trans read.symm
  · obtain ⟨_,apply,write⟩ := Delta.patch_at h act.ran (k:="dead") (x:=Casting.expr "G3.死亡集")
      (containsWrite_mem (by rw [node];decide +kernel))
    obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init (.extend reach act.edge)).1.1 "dead" _ rfl
    change u.now.lookup "dead" = _ at read
    rw [write] at read;cases read
    obtain ⟨_,rfl,_⟩ := typed_many ty
    intro x pos
    rw [Invariant.items,write] at pos
    have old := no_fresh frozen safe apply (x:=x) ⟨_,_,_,rfl,pos⟩
    rw [Invariant.items,board_visible _ "dead" (by decide),
      h.frame (by rw [node];decide +kernel)] at old
    exact old

end Joint.ModuleSupport.Origin.Track
