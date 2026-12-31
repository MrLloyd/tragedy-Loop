import Protagonist.ModuleEndDemandFailure

/-! G4 死时的公共失败等价于实在来源列带失败、同批无主死且旧无失败。
    反向只从失败消息自身的语法分支取值，幕后标签与揭示均不能替代。 -/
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


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


theorem from_trigger {x y}
    (run : eval lib snap env Dusk.triggerMessages = .ok raw)
    (msg : Has (.pair x (.pair (.key "文本" "失败") y)) raw) :
    eval lib snap env failGuard = .ok (.b true) := by
  have exclude {e val}
      (check : Tagged.clean 203 (fun _ => false) false none e = true)
      (read : eval lib snap env e = .ok val)
      (seen : Has (.pair x (.pair (.key "文本" "失败") y)) val) : False := by
    have cert := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
      (Tagged.none_acc env) check read
    exact (by decide : Tagged.allowed 203 "失败" ≠ true) (cert _ seen _ _ rfl _ _ rfl)
  rw [final_part] at run
  rcases Agree.from_cat run msg with ⟨_,r,m⟩|⟨_,r,m⟩
  · exact False.elim (exclude (by decide +kernel) r m)
  rcases Agree.from_cat r m with ⟨_,r,m⟩|⟨_,r,m⟩
  · exact False.elim (exclude (by decide +kernel) r m)
  rcases Agree.from_cat r m with ⟨_,r,m⟩|⟨_,r,m⟩
  · exact False.elim (exclude (by decide +kernel) r m)
  rcases or_cond r with ⟨gate,_⟩|⟨_,none⟩
  · exact gate
  · rw [Death.nothing,E.empty,eval.eq_1] at none
    cases none
    obtain ⟨_,_,_,eq,hit⟩ := m
    cases eq;contradiction

theorem trigger_call : Linked Round.program.library "G4.死时全消息" "_单位"
    Dusk.triggerMessages := ⟨_,_,rfl,rfl,rfl⟩

theorem trigger_iff (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s)
    (h : FromStep s n l ms env mid raw old post wire) (node : onTrigger n.node = true)
    (seat : a ∈ who) :
    sentFailure (slice s a ms) ↔ fatal s ∧ ¬danger (Rule.Source.view mid) ∧ ¬demand s.now "失败" := by
  obtain ⟨flag,actual,test⟩ := death_test init prev h node
  have shape := node
  simp only [onTrigger,Bool.and_eq_true] at shape
  have read := h.read
  rw [Rule.Source.actual_view h.node,sameE_eq shape.2,unit_call trigger_call] at read
  have sys := sync init prev h shape.1.1.1.1.2
  constructor
  · intro seen
    obtain ⟨b,mem,kind⟩ := seen
    obtain ⟨_,m,inside,_,tag,_⟩ := Tagged.receipt init prev h mem
      (by unfold Read.kind at kind;rw [Action.relevant,kind];rfl)
    obtain ⟨x,y,msg,_⟩ := Tagged.message h.decoded inside
    rw [kind] at tag
    rw [tag] at msg
    have guard := from_trigger read msg
    have first := (checked_both (a:=Dusk.keyDeath) guard).1
    rw [test] at first
    refine ⟨actual.mpr (V.b.inj (Except.ok.inj first)),?_,?_⟩
    · intro threat
      have quiet := checked_each (es := [Dusk.keyDeath,no Death.frozen.second.second,
        no ((f "demands").has (txt "失败"))]) guard _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [Casting.no,eval.eq_4,danger_true threat] at quiet
      cases quiet
    intro before
    have no := checked_each (es := [Dusk.keyDeath,no Death.frozen.second.second,
      no ((f "demands").has (txt "失败"))]) guard _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [Casting.no,eval.eq_4,sys.read _ (flag:=true) (by simp [before])] at no
    cases no
  · rintro ⟨hit,noHero,none⟩
    obtain ⟨_,_,installed⟩ := h.before
    have full := install_complete (Invariant.reachable_layout init prev).1 installed
    apply issued h seat
    apply emitted _ read
    cases actual.mp hit
    exact and_eval (test _ _) (and_eval (Death.eval_at_un .not (safe_false noHero full rfl))
      (and_eval (Death.eval_at_un .not (sys.read _ (flag:=false) (by simp [none]))) true_eval))

end Prior

end Joint.ModuleSupport.Delta
