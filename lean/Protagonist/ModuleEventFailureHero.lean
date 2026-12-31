import Protagonist.ModuleEventFailureClear

/-! 第七阶段的两种实际主死提交分别在 311 与 42。旧盘尚无要求、
    本席未收到主死时，中盘不能为主死，提交后两项仍为空。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace EventFailure
open Prior Origin.Incident
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {note key actor : String} {middle late : List Read}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def heroWire : Message := ⟨who,"主人公死亡",[]⟩
def heroValue := V.pair Constants.seats (.pair (.key "文本" "主人公死亡") (.many .seq Casting.textT []))
def hero (xs : List Read) := ∃ b ∈ xs, b.kind = "主人公死亡"

theorem master_issued (h : FromStep s n l ms env mid raw old post wire)
    (seat : a ∈ who) (hit : Has heroValue raw) : hero (slice s a ms) := by
  have posted (dec : messages raw = .ok old) : heroWire ∈ old := by
    obtain ⟨kind,ty,rows,rfl,inside⟩ := hit
    clear h
    cases kind <;> try contradiction
    induction rows generalizing old with
    | nil => contradiction
    | cons x xs ih =>
      rw [messages,List.mapM_cons] at dec
      obtain ⟨m,read,rest⟩ := ok_bind dec
      obtain ⟨ms,more,done⟩ := ok_bind rest
      cases done
      rcases List.mem_cons.mp inside with hx|m
      · subst x
        have one : m = heroWire := (Except.ok.inj read).symm
        exact List.mem_cons.mpr (.inl one.symm)
      · exact List.mem_cons_of_mem _ (ih m more)
  obtain ⟨b,mem,eq⟩ := receipt_in (m := ("主人公死亡",[])) h rfl
    ⟨heroWire,posted h.decoded,seat,rfl⟩
  exact ⟨b,mem,congrArg Prod.fst eq⟩

theorem if_hero (sys : system s snap) (clean : clear s) (threat : danger snap)
    (read : eval Round.program.library snap env (Casting.expr "G3.主死公告") = .ok val) :
    Has heroValue val := by
  obtain ⟨input,_,entry⟩ := Friendly.Evidence.extracted hero_link read
  change eval heroLib snap [(heroDef.arg,input)] Death.heroMessage = _ at entry
  have yes : eval heroLib snap [(heroDef.arg,input)] Death.freshHero = .ok (.b true) :=
    and_eval (danger_true threat) (Death.eval_at_un .not
      (sys.read _ (flag:=false) (by simp [clean.1])))
  rw [Death.heroMessage,Death.eval_cond yes,if_pos rfl,Death.announce,E.one,eval.eq_4,
    E.pair,E.pair,eval.eq_5,eval.eq_5,Death.everyone,E.key,Death.words,eval.eq_1,eval.eq_1,
    eval.eq_1] at entry
  cases entry
  exact ⟨_,_,_,rfl,List.mem_cons_self⟩

theorem death_nodes : Round.program.nodes.all (fun n =>
    ![311,42].contains n.point || (Rule.Source.prior n "demands" &&
      containsWrite n.effect.patch "demands" (Casting.expr "G3.要求") &&
      (sameE n.effect.messages (Casting.expr "G3.主死公告") ||
       sameE n.effect.messages Event.commitMessages ||
       sameE n.effect.messages (Event.commitMessages.cat KeyImpact.follow)))) :=
    by decide +kernel

theorem step_no_hero (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire) (seat : a ∈ who)
    (pt : n.node.point ∈ [311,42]) (clean : clear s) (silent : ¬hero (slice s a ms)) :
    clear t := by
  have node := List.all_eq_true.mp death_nodes _ h.node
  rw [List.contains_iff_mem.mpr pt,Bool.not_true,Bool.false_or] at node
  simp only [Bool.and_eq_true,Bool.or_eq_true] at node
  have sys := sync init prev h node.1.1
  have safe : ¬danger (Rule.Source.view mid) := by
    intro bad
    apply silent
    apply master_issued h seat
    have read := h.read
    rw [Rule.Source.actual_view h.node] at read
    rcases node.2 with (direct|main)|follow
    · rw [sameE_eq direct] at read
      exact if_hero sys clean bad read
    · rw [sameE_eq main] at read
      exact cat_right read fun _ r => if_hero sys clean bad r
    · rw [sameE_eq follow] at read
      exact cat_left read fun _ v => cat_right v fun _ r => if_hero sys clean bad r
  obtain ⟨_,run,put⟩ := patch_at h act.ran (containsWrite_mem node.1.2)
  obtain ⟨x,_,entry⟩ := Friendly.Evidence.extracted master_link run
  change eval masterLib (Rule.Source.view mid) [(masterDef.arg,x)] Death.demandsAfter = _ at entry
  rcases or_cond entry with ⟨yes,_⟩|⟨_,idle⟩
  · obtain ⟨_,_,inst⟩ := h.before
    have full := install_complete (Invariant.reachable_layout init prev).1 inst
    have hit := (checked_both yes).1
    rw [safe_false safe full rfl] at hit
    cases hit
  · have same := passed sys idle put
    simpa only [clear,demand,Invariant.items,same] using clean

end EventFailure

end Joint.ModuleSupport.Delta
