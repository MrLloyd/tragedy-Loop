import Protagonist.ModuleLetterDraw

/-! 凡在 LL 实际抵达商议或以后的游戏状态，真实双射已写入。
    对任意之后停点的所有收件席仍使用该一份双射。 -/
namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Casting Rule.Event.Evidence
open Joint.ModuleSupport.Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {j : Lean.Json} {root s t u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {r : Read}

def earlyKeys := ["首队长","轮前","手下初区","字母"]

def before (s : State) := loopN s = 1 ∧ ∃ k ∈ earlyKeys, s.pc = pcAt k

def advance (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k =>
      if n.key == "字母" then k == "商议" else
      stableField n "loop" &&
      (earlyKeys.contains k ||
        ((sameE g (no Flow.needDraw) || sameE g (both (no Flow.hand) (no Flow.needDraw))) &&
          grant Round.program.schema n.point .now "loop" == some .nat &&
          grant Round.program.schema n.point .now "m" == some scopeT))
  | _ => false

theorem progress : Round.program.nodes.all (fun n => !earlyKeys.contains n.key ||
    n.effect.exits.all fun e => advance n e.1 (target e.2)) = true := by decide +kernel

def Active (s : State) := locked s ∧
  ∃ xs ∈ Finale.orders.map Prod.snd, s.now.lookup "letters" = some (Texts xs)

theorem edge_data (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (edge : step Round.program s l = .ok t) :
    ∃ n env guard out, Transit s t l n env guard out ∧
      normalize Round.program s = .ok (some n) ∧ l ∈ n.labels := by
  obtain ⟨n,norm,lab,run⟩ := edge_iff.mp edge
  rcases (Finale.round_prefix init reach).2 with ⟨k,pc⟩|⟨_,_,done⟩
  · obtain ⟨gs,_,endEq,_⟩ := resolve_necessary Invariant.installed_verify
      (Invariant.reachable_layout init reach).1 (normalized_at pc norm)
    obtain ⟨name,member,active⟩ := active_node gs
    obtain ⟨env,g,out,bound,mem,hit,land⟩ := Agree.taken_exit run
    rw [endEq] at land
    exact ⟨_,_,_,_,⟨by rw [name]; exact pc,member,yes_eval active,edge,run,bound,mem,hit,land⟩,norm,lab⟩
  · simp [normalize,done] at norm

theorem always (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (ll : ModuleLL root.now) (path : Reach Round.program root t) :
    ModuleLL t.now ∧ (before t ∨ Active t) := by
  induction path with
  | initial =>
    have one : root.now.lookup "loop" = some (.n 1) :=
      initial_field init (by decide) (by decide +kernel) rfl
    exact ⟨ll,.inl ⟨by simp [loopN,Invariant.nat,one],"首队长",by decide,(Finale.initial_control init).2⟩⟩
  | @extend s t l pre edge ih =>
    obtain ⟨mode,prior⟩ := ih
    have fixed := Invariant.write_locked (p := Round.program)
      (Invariant.no_config_write _ _ "m" (by decide)) edge
    refine ⟨fixed.trans mode,?_⟩
    rcases prior with ⟨one,k,early,pc⟩ | ⟨lock,xs,perm,saved⟩
    · obtain ⟨n,env,g,out,tr,norm,lab⟩ := edge_data init pre edge
      have atKey : n.node.key ∈ earlyKeys := (same_pc (pc.symm.trans tr.pc)) ▸ early
      have tested := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp progress _ tr.mem)).resolve_left
        (by simp [atKey])
      have hop : advance n.node g (target out) = true :=
        List.all_eq_true.mp tested (g,out) tr.entry
      cases dest : target out <;> rw [dest] at hop <;> try contradiction
      rename_i next
      have whereTo := tr.link dest
      rw [advance] at hop
      split at hop
      · rename_i draw
        have done : t.pc = pcAt "商议" := whereTo.trans (congrArg pcAt (beq_iff_eq.mp hop))
        refine .inr ⟨?_,writes tr norm lab (beq_iff_eq.mp draw)⟩
        rw [locked,done]
        exact ⟨by decide,by decide,by decide,fun bad => False.elim ((by decide : pcAt "商议" ≠ pcAt "手下初区") bad)⟩
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hop
      rcases hop with ⟨stable,onList|⟨⟨test,loop⟩,game⟩⟩
      · exact .inl ⟨by rw [loopN,Invariant.nat,tr.unchanged stable];exact one,next,onList,whereTo⟩
      have noDraw : eval Round.program.library (Rule.Progress.view n.node.point s) (env ++ n.env)
          (no Flow.needDraw) = .ok (.b true) := by
        have check := tr.guard
        rcases test with h|h
        · rw [sameE_eq h] at check;exact check
        · rw [sameE_eq h] at check;exact (checked_both check).2
      have now : (Rule.Progress.view n.node.point s).now.lookup "loop" = some (.n 1) := by
        rw [window loop,read_nat (Invariant.reachable_layout init pre).1 loop]
        exact congrArg (some ∘ V.n) one
      have moduleEq := (window game).trans mode
      simp [no,Flow.needDraw,moduleIs,both,E.eq,E.key,E.n,eval.eq_1,eval.eq_4,eval.eq_5,
        eval.eq_6,field_now now,field_now moduleEq,Bind.bind,Except.bind,
        Pure.pure,Except.pure,Unary.apply,Binary.apply] at noDraw
    · have next := step_lock init pre edge lock
      exact .inr ⟨next.1,xs,perm,next.2.trans saved⟩

theorem during (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (ll : ModuleLL root.now) (path : Reach Round.program root s) {key}
    (pc : s.pc = pcAt key) (late : key ∉ earlyKeys) (rest : Reach Round.program s t)
    (q : Query) (v : Joint.View) :
    ∃ xs ∈ (Finale.orders.map Prod.snd).filter (authorized (observed t q v)),
      s.now.lookup "letters" = some (Texts xs) ∧ t.now.lookup "letters" = some (Texts xs) := by
  rcases (always init ll path).2 with ⟨_,k,m,found⟩|⟨lock,xs,valid,got⟩
  · exact False.elim (late (same_pc (found.symm.trans pc) ▸ m))
  have later := tail init path lock rest
  have done := later.2.2.trans got
  exact ⟨_,List.mem_filter.mpr ⟨valid,authorized_order init later.1 q v done⟩,got,done⟩

end Joint.ModuleSupport.Letters
