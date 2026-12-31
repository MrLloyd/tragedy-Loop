import Protagonist.ModuleLetterBank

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

variable {phase : String}

theorem counted {stop} (proof : LockedAt g xs stop w phase wins)
    (same : ∀ m ∈ ["死亡","沟通"], u.now.lookup m = w.lookup m) :
    LockedAt g xs stop u.now phase wins := by
  refine ⟨proof.phaseOK,proof.side,proof.notOff,proof.names,?_⟩
  have mem : marker phase ∈ ["死亡","沟通"] := by unfold marker;split <;> decide
  rw [Invariant.items,same _ mem]
  exact proof.count

theorem tick_data (e : Transit t u l n env guard out)
    (key : n.node.key = "五任意" ∨ n.node.key = "交替")
    (blank : t.now.lookup "winners" = some (seatsOf []))
    (look : u.now.lookup "winners" = some wins) (ne : wins ≠ seatsOf [])
    (stage : u.now.lookup "phase" = some (.key "文本" phase)) :
    eval Round.program.library (Rule.Progress.view n.node.point t) (env ++ n.env)
      (midLock phase) = .ok wins := by
  have check := List.all_eq_true.mp writesGraph _ e.mem
  have patch := (after_tick e key).2.2
  rcases key with five|nine
  · have write := (Bool.and_eq_true_iff.mp check).2
    simp only [five,bne_self_eq_false,Bool.false_or] at write
    obtain ⟨_,read,eq⟩ := lock_move e write (by decide +kernel)
    cases Option.some.inj (look.symm.trans eq)
    rcases or_cond read with ⟨yes,won⟩|⟨_,kept⟩
    · rw [five,if_neg (by decide)] at patch
      obtain ⟨_,_,val,hit,_,same⟩ := Phase.stage_value e.run e.bound
        (Bool.and_eq_true_iff.mp write).1 patch
      have pass := frame_eval (fields:=lockReads) (fun k m => same k (fun h =>
        (by decide : "finaleRecords" ∉ lockReads) (h ▸ m))) _ lock_closed (Phase.onEnd "6")
        (env ++ n.env) (by decide +kernel)
      rw [pass,Phase.onEnd] at val
      change eval Round.program.library (Rule.Progress.view n.node.point t) (env ++ n.env)
        (E.cond Round.isEnd (txt "6") (Casting.f "phase")) = _ at val
      rw [Death.eval_cond yes,if_pos rfl,txt,E.key,eval.eq_1] at val
      cases val
      have phase6 := (V.key.inj (Option.some.inj (stage.symm.trans hit))).2
      rw [phase6];exact won
    rw [field_now ((winner_at e.mem).trans blank)] at kept
    exact False.elim (ne (Except.ok.inj kept).symm)
  have write := (Bool.and_eq_true_iff.mp check).1
  simp only [nine,bne_self_eq_false,Bool.false_or] at write
  obtain ⟨_,read,eq⟩ := lock_move e write (by decide +kernel)
  cases Option.some.inj (look.symm.trans eq)
  simp only [nine,beq_self_eq_true,if_true] at patch
  obtain ⟨_,_,val,hit,_⟩ := Phase.stage_value e.run e.bound (Bool.and_eq_true_iff.mp write).1 patch
  rw [txt,E.key,eval.eq_1] at val
  cases val
  rw [(V.key.inj (Option.some.inj (stage.symm.trans hit))).2];exact read

theorem raised_lock (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : ModuleLL root.now) (seat : a ∈ who)
    (prev : Reach Round.program root t) (e : Transit t u l n env guard out)
    (pc : u.pc = pcAt k) (raised : Raised n.node k)
    (order : xs ∈ Finale.orders.map Prod.snd) (saved : u.now.lookup "letters" = some (Texts xs))
    (look : u.now.lookup "winners" = some wins) (ne : wins ≠ seatsOf [])
    (stage : u.now.lookup "phase" = some (.key "文本" phase)) :
    LockedAt g xs (off s g d (Received u a)) u.now phase wins := by
  have reached := Reach.extend prev e.raw
  have away : n.node.key ∉ pending := by
    rcases raised with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> decide
  have late : k ∉ beforeReset := by rcases raised with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have here : k ∉ Plot.awaySites := by rcases raised with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have blank := vacant_exact init.1 prev (off_tail init.1 prev _ e.pc away)
  have vacant0 : (Rule.Progress.view n.node.point t).now.lookup "winners" = some (seatsOf []) :=
    (winner_at e.mem).trans blank
  by_cases key : n.node.key = "拒绝判定"
  · obtain ⟨deny,shape⟩ := Gift.reply_node e.mem key
    obtain ⟨_,run,eq⟩ := response_write e shape
    cases Option.some.inj (look.symm.trans eq)
    rcases or_cond run with ⟨_,kept⟩|⟨yes,win⟩
    · rw [field_now vacant0] at kept
      exact False.elim (ne (Except.ok.inj kept).symm)
    obtain ⟨seen,clock,vs,contacts,wrote⟩ := accepted e key shape yes
      (Invariant.reachable_layout init.1 reached).1
    have b := seen.board dec init reached pc late here seat
    have f := seen.fields dec init reached ll order saved
    exact (f.response b dec init reached (seen _ (by decide)) vacant0
      ((phase_at e.mem).trans (clock.symm.trans stage)) win ne contacts wrote).2
  have tick : n.node.key = "五任意" ∨ n.node.key = "交替" := by
    rcases raised with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact .inr h
    · exact .inl h
    contradiction
  obtain ⟨seen,marks,_⟩ := after_tick e tick
  have b := seen.board dec init reached pc late here seat
  have f := seen.fields dec init reached ll order saved
  have lock := f.lock_now b.cast (freshOff dec init reached b (seen _ (by decide)))
    (phase:=phase) (arg:=txt phase) (by rw [txt,E.key,eval.eq_1];rfl) vacant0
    (tick_data e tick blank look ne stage) ne
  apply counted lock
  have auth : ["死亡","沟通"].all (fun k => (grant Round.program.schema 0 .now k).isSome) = true :=
    by decide +kernel
  intro m mem
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp auth _ mem)
  rw [marks _ mem,any_view e.mem,window read]

theorem pending_lock (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : ModuleLL root.now) (seat : a ∈ who)
    (reach : Reach Round.program root u) (pc : u.pc = pcAt k)
    (order : xs ∈ Finale.orders.map Prod.snd) (saved : u.now.lookup "letters" = some (Texts xs))
    (stage : u.now.lookup "phase" = some (.key "文本" phase)) :
    u.now.lookup "winners" = some (seatsOf []) ∨
      ∃ wins, u.now.lookup "winners" = some wins ∧ wins ≠ seatsOf [] ∧
        LockedAt g xs (off s g d (Received u a)) u.now phase wins := by
  cases reach with
  | initial => exact .inl (Rule.Event.Evidence.initial_field init.1 (by decide) (by decide +kernel) rfl)
  | extend prev edge =>
    obtain ⟨_,_,_,_,e⟩ := transit Invariant.installed_verify init.1 prev edge
    have reach := Reach.extend prev edge
    rcases alternatives e (off_tail init.1 prev) pc with empty|raised
    · exact .inl (vacant_exact init.1 reach empty)
    obtain ⟨val,look,_⟩ := state_read (Invariant.reachable_layout init.1 reach).1
      (key:="winners") (pt:=0) (t:=Finale.ownersT) (by decide +kernel)
    by_cases eq : val = seatsOf []
    · exact .inl (eq ▸ look)
    exact .inr ⟨_,look,eq,raised_lock dec init ll seat prev e pc raised order saved look eq stage⟩

end Joint.ModuleSupport.Letters
