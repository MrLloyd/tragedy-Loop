import Protagonist.ModuleLetterPass

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}

def OffTail (t : State) := ∀ k, t.pc = pcAt k → k ∉ pending → vacant t

def Raised (n : Node) (k : String) :=
  (n.key = "交替" ∧ k = "九步尾") ∨ (n.key = "五任意" ∧ k = "六步尾") ∨
    (n.key = "拒绝判定" ∧ k = "任意步尾")

theorem vacant_exact (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (empty : vacant t) :
    t.now.lookup "winners" = some (seatsOf []) := by
  have grant' : grant Round.program.schema 0 .now "winners" = some Finale.ownersT := by decide +kernel
  obtain ⟨z,member,ty⟩ := Rule.Space.Safety.permission grant'
  obtain ⟨_,hit,typed⟩ := (Invariant.reachable_layout init reach).1.1 "winners" _ member
  change Finale.ownersT = z.ty at ty
  rw [← ty] at typed
  obtain ⟨vs,rfl,_⟩ := typed_many typed
  change t.now.lookup "winners" = some _ at hit
  rw [vacant,Invariant.items,hit] at empty
  change vs = [] at empty
  subst vs
  exact hit

theorem lock_move (e : Transit t u l n env guard out)
    {x} (check : writesWin n.node x)
    (safe : readsWithin lockReads lockKeys x = true) :
    ∃ v, eval Round.program.library (Rule.Progress.view n.node.point t) (env ++ n.env) x =
      .ok v ∧ u.now.lookup "winners" = some v := by
  obtain ⟨_,v,h,run,look⟩ := locked_write e check
  have keep : "finaleRecords" ∉ lockReads := by decide
  rw [frame_eval (fun k m => h k (fun e => keep (e ▸ m))) _ lock_closed _ _ safe] at run
  exact ⟨v,run,look⟩

theorem different_cmd (guard : eval lib snap env Round.isAct = .ok (.b true) ∨
    eval lib snap env Round.isFriend = .ok (.b true)) :
    eval lib snap env Round.isEnd = .ok (.b false) := by
  rcases guard with a|a <;> obtain ⟨_,read,eq⟩ := equality_arg a <;>
    rw [eq.mpr rfl] at read <;> exact test_eq read

theorem kept_vacant (prev : vacant t)
    (look : u.now.lookup "winners" = t.now.lookup "winners") : vacant u := by
  rwa [vacant,Invariant.items,look]

theorem guard_five (e : Transit t u l n env guard out)
    (key : n.node.key = "五任意") (prev : vacant t)
    (test : sameE guard Round.isAct = true ∨ sameE guard Round.isFriend = true ∨
      sameE guard (both Round.isEnd (Casting.empty (midLock "6"))) = true) : vacant u := by
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp writesGraph _ e.mem)).2
  simp only [key,bne_self_eq_false,Bool.false_or] at check
  obtain ⟨_,read,look⟩ := lock_move e check (by decide +kernel)
  have yes := e.guard
  by_cases cond : sameE guard (both Round.isEnd (Casting.empty (midLock "6"))) = true
  · rw [sameE_eq cond] at yes
    obtain ⟨ended,empty⟩ := checked_both yes
    rw [optionalWin,Death.eval_cond ended,if_pos rfl] at read
    exact clear rfl read look empty
  have no := different_cmd (lib:=Round.program.library)
    (snap:=Rule.Progress.view n.node.point t) (env:=env ++ n.env) (by
      rcases test with eq|eq|eq
      · rw [sameE_eq eq] at yes;exact .inl yes
      · rw [sameE_eq eq] at yes;exact .inr yes
      · contradiction)
  rw [optionalWin,Death.eval_cond no,if_neg (by decide),Casting.f,eval.eq_3,readAt] at read
  exact kept_vacant prev (look.trans ((need_hit read).symm.trans (winner_at e.mem)))

theorem response_write (e : Transit t u l n env guard out)
    {deny} (shape : Gift.ResponseAt n.node deny) :
    ∃ v, eval Round.program.library (Rule.Progress.view n.node.point t) (env ++ n.env)
      (responseWin deny) = .ok v ∧ u.now.lookup "winners" = some v := by
  refine simple_lookup e.run e.bound shape.2.1 ?_
  rw [shape.2.2.1]
  exact List.mem_iff_getElem?.mpr ⟨3,rfl⟩

theorem follow_clear (e : Transit t u l n env guard out)
    (key : n.node.key = "拒绝判定") (pc : u.pc = pcAt "友好发动") : vacant u := by
  obtain ⟨deny,shape⟩ := Gift.reply_node e.mem key
  obtain ⟨v,read,look⟩ := response_write e shape
  have choice := e.entry
  rw [shape.2.2.2.1,Flow.fork] at choice
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with a|b
  · cases a
    obtain ⟨no,emp⟩ := checked_both e.guard
    have rejected := unnot no
    rw [responseWin,Death.eval_cond rejected,if_neg (by decide)] at read
    exact clear rfl read look emp
  cases b
  have hit := same_pc ((e.link (k := "任意步尾") rfl).symm.trans pc)
  exact False.elim ((by decide : "任意步尾" ≠ "友好发动") hit)

theorem alternatives (e : Transit t u l n env guard out) (prev : OffTail t)
    (pc : u.pc = pcAt k) : vacant u ∨ Raised n.node k := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp lock_graph _ e.mem) (guard,out) e.entry
  change progressWin n.node guard (target out) = true at test
  simp only [e.jump pc,progressWin,continueAt,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq] at test
  rcases test with ((((reset|⟨fixed,away⟩)|⟨tail,g⟩)|⟨nine,dest⟩)|⟨five,dest⟩)|⟨reply,dest⟩
  · left
    rw [vacant,Invariant.items,Rule.Event.Evidence.cleared e.run reset];rfl
  · exact .inl (kept_vacant (prev _ e.pc (by simpa using away)) (e.unchanged fixed))
  · obtain ⟨_,_,hold,read,look⟩ := locked_write e tail
    exact .inl (clear (frame_read _ hold) read look (condition_eval g e.guard))
  · rcases dest with rfl|cond
    · exact .inr (.inl ⟨nine,rfl⟩)
    have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp writesGraph _ e.mem)).1
    simp only [nine,bne_self_eq_false,Bool.false_or] at check
    obtain ⟨_,read,look⟩ := lock_move e check (by decide +kernel)
    have yes := e.guard
    rw [sameE_eq cond] at yes
    exact .inl (clear rfl read look yes)
  · rw [or_assoc,or_assoc] at dest
    rcases dest with rfl|test
    · exact .inr (.inr (.inl ⟨five,rfl⟩))
    exact .inl (guard_five e five (prev _ e.pc (by rw [five];decide)) test)
  · rcases dest with rfl|rfl
    · exact .inr (.inr (.inr ⟨reply,rfl⟩))
    exact .inl (follow_clear e reply pc)

theorem off_tail (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) : OffTail t := by
  induction reach with
  | initial =>
    have read : root.now.lookup "winners" = some (seatsOf []) :=
      Rule.Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    intro _ _ _
    rw [vacant,Invariant.items,read];rfl
  | extend prev edge ih =>
    obtain ⟨_,_,_,_,tr⟩ := transit Invariant.installed_verify init prev edge
    intro k pc away
    rcases alternatives tr ih pc with ok|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ok
    all_goals exact False.elim (away (by decide))

end Joint.ModuleSupport.Letters
