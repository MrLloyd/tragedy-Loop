import Protagonist.ModuleLetterTick
import Protagonist.ModuleRoundSeats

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

def corridor := ["六友好","九任意","换日","轮末","奖励","快照","分流"]
def storedAt (n : Node) := containsWrite n.effect.pre "finaleRecords" Round.eligibilityData &&
  !(n.effect.patch.map Prod.fst).contains "finaleRecords"

def forward (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump key => !corridor.contains key || (bank.all (stableField n) &&
      (storedAt n || (corridor.contains n.key && stableField n "finaleRecords")))
  | _ => true

theorem carry_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => forward n (target e.2))) = true := by decide +kernel

def Saved (u : State) := ∃ snap env v, Measured snap u ∧
  eval Round.program.library snap env Round.eligibilityData = .ok v ∧ u.now.lookup "finaleRecords" = some v

theorem saved_at (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root u) (pc : u.pc = pcAt k) (inRange : k ∈ corridor) : Saved u := by
  induction reach generalizing k with
  | initial =>
    have eq := same_pc ((Finale.initial_control init).2.symm.trans pc)
    subst k
    exact False.elim ((by decide : "首队长" ∉ corridor) inRange)
  | extend reach edge ih =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init reach edge
    have check := List.all_eq_true.mp (List.all_eq_true.mp carry_graph _ e.mem) (g,out) e.entry
    rw [e.jump pc] at check
    simp only [forward,List.contains_iff_mem.mpr inRange,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at check
    have eq := fun a m => e.unchanged (List.all_eq_true.mp check.1 a m)
    rcases check.2 with fresh|⟨source,steady⟩
    · obtain ⟨pre,rest⟩ := Bool.and_eq_true_iff.mp fresh
      obtain ⟨_,_,read,look⟩ := Rule.Event.Evidence.pre_lookup e.run
        (containsWrite_mem pre) (by simpa using rest)
      exact ⟨_,_,_,fun a m => (view_bank e a m).trans (eq a m).symm,read,look⟩
    obtain ⟨_,_,_,h,read,look⟩ := ih e.pc source
    exact ⟨_,_,_,fun a m => (h a m).trans (eq a m).symm,read,(e.unchanged steady).trans look⟩

theorem saved_off (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (seat : a ∈ who) (reach : Reach Round.program root u)
    (pc : u.pc = pcAt "分流") (f : LetterFields g xs snap)
    (read : snap.now.lookup "finaleRecords" = u.now.lookup "finaleRecords") :
    Frozen snap (off s g d (Received u a)) := by
  obtain ⟨_,env,_,h,run,look⟩ := saved_at init.1 reach pc (by decide)
  have b := h.board dec init reach pc (by decide) (by decide) seat
  obtain ⟨ys,ok,same⟩ := eligibility dec init reach b (h _ (by decide)) listLink env
  cases Except.ok.inj (ok.symm.trans run)
  exact f.freeze b.cast (read.trans look) same

def afterNames := "C推理" :: earlyNames
def atDecision (n : Node) (guard : E) : Rule.Space.Cost.Target → Bool
  | .jump k => !plainKeys.contains k || singleWrite n "phase" Round.phaseAfter ||
    (plainKeys.contains n.key && (stableField n "phase" ||
    (sameE guard Flow.x && singleWrite n "phase" caption) ||
    (n.effect.pre.isEmpty && n.effect.patch.any fun w =>
      w.1 == "phase" && phaseValues afterNames w.2)))
  | _ => true

theorem decision_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => atDecision n e.1 (target e.2))) = true := by decide +kernel

theorem decision_phase (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root u) (pc : u.pc = pcAt k) (end_ : k ∈ plainKeys) :
    phaseIn u.now afterNames := by
  induction reach generalizing k with
  | initial => exact ⟨_,by decide,(initial_time init).2.2⟩
  | @extend t u l prev edge ih =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have check := List.all_eq_true.mp (List.all_eq_true.mp decision_graph _ e.mem) (g,out) e.entry
    rw [e.jump pc] at check
    simp only [atDecision,List.contains_iff_mem.mpr end_,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq,List.isEmpty_iff,
      List.any_eq_true] at check
    rcases check with wrote|⟨known,old⟩
    · obtain ⟨_,_,name,_,_,phase⟩ := covers_time (Invariant.reachable_layout init (Reach.extend prev edge)).1.1
      have allowed := beyond e wrote phase
      exact ⟨_,(by decide : ["终局","商议","C推理","决战准备"] ⊆ afterNames) allowed,phase⟩
    have earlier := ih e.pc known
    rcases old with (fixed|⟨test,write⟩)|⟨pre,⟨⟨key,x⟩,mem,h,good⟩⟩
    · exact e.keep_phase earlier fixed
    · obtain ⟨_,value,look⟩ := e.write write
      have hit := e.guard
      rw [sameE_eq test] at hit
      rw [caption,Death.eval_cond hit,if_pos rfl,txt,E.key,eval.eq_1] at value
      cases value
      exact ⟨"决战准备",by decide,look⟩
    · change key = "phase" at h
      subst key
      obtain ⟨_,value,look⟩ := simple_lookup e.run e.bound pre mem
      have before : phaseIn (Rule.Progress.view n.node.point t).now afterNames := by
        unfold phaseIn
        rw [phase_at e.mem]
        exact earlier
      obtain ⟨q,m,rfl⟩ := phase_eval before good value
      exact ⟨q,m,look⟩

end Joint.ModuleSupport.Letters
