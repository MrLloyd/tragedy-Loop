import Protagonist.ModuleEndDemandExtra

/-! 主死公告只能来自正式 G3.主死公告。把 311 的原始批列、
    108 的主动失败、跟随和 G9 幕后消息逐一从可能来源中剔除。 -/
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


def danger (s : Snapshot) := ∃ x y, s.now.lookup "frozenDeath" =
  some (.pair x (.pair y (.b true)))

def demand (r : Row) (k : String) := V.key "文本" k ∈ Invariant.items r "demands"

def review (batch : Bool) : E → Bool
  | .bin .append a b => review batch a && review batch b
  | x => sameE x (Casting.expr "G3.主死公告") ||
      (batch && sameE x Origin.notices) ||
      Tagged.clean 109 (Tagged.permit 109) false none x

theorem reviewed : Round.program.nodes.all (fun n =>
    !Tagged.allowed n.point "主人公死亡" ||
    review (n.point == 311 && Rule.Source.prior n "eventBatch") n.effect.messages) := by decide +kernel

open Rule.Friendly.Evidence

def heroDef := pureDef "G3.主死公告" Death.messages Death.heroMessage
def heroLib := after Round.program.library heroDef.key
theorem hero_link : locate heroDef.key Round.program.library = some (heroDef,heroLib) := rfl

theorem hero_fired {x y}
    (run : eval Round.program.library snap env (Casting.expr "G3.主死公告") = .ok val)
    (msg : Has (.pair x (.pair (.key "文本" "主人公死亡") y)) val) : danger snap := by
  obtain ⟨_,_,body⟩ := extracted hero_link run
  change eval _ _ _ Death.heroMessage = _ at body
  rcases or_cond body with ⟨fresh,_⟩|⟨_,none⟩
  · have hit := (checked_both fresh).1
    rw [E.second,eval.eq_4,E.second,eval.eq_4,Death.frozen,f,eval.eq_3,readAt] at hit
    obtain ⟨v,read,tail⟩ := ok_bind hit
    obtain ⟨w,read,rest⟩ := ok_bind read
    have atField := need_hit read
    cases v <;> try contradiction
    cases tail
    cases w <;> try contradiction
    cases rest
    exact ⟨_,_,atField⟩
  · rw [Death.nothing,E.empty,eval.eq_1] at none
    cases none
    obtain ⟨_,_,_,eq,h⟩ := msg
    cases eq;contradiction

theorem from_hero {batch : Bool} {x y}
    (held : batch = true → Origin.Track.Batch PlainRow snap.now)
    (checked : review batch expr = true)
    (run : eval Round.program.library snap env expr = .ok val)
    (msg : Has (.pair x (.pair (.key "文本" "主人公死亡") y)) val) : danger snap := by
  induction expr using review.induct generalizing val with
  | case1 a b ia ib =>
    rw [review,Bool.and_eq_true] at checked
    rcases Agree.from_cat run msg with ⟨_,r,m⟩|⟨_,r,m⟩
    · exact ia checked.1 r m
    · exact ib checked.2 r m
  | case2 e _ =>
    have cases' : (sameE e (Casting.expr "G3.主死公告") ||
        (batch && sameE e Origin.notices) ||
        Tagged.clean 109 (Tagged.permit 109) false none e) = true := by
      rw [review] at checked
      exact checked
      all_goals assumption
    simp only [Bool.or_eq_true,Bool.and_eq_true] at cases'
    rcases cases' with (k|⟨batch,k⟩)|quiet
    · rw [sameE_eq k] at run
      exact hero_fired run msg
    · rw [sameE_eq k] at run
      exact False.elim (readNotices (held batch) run _ msg _ _ rfl _ _ rfl rfl)
    · have ok := Tagged.clean_ok (fun _ h _ _ _ r => Tagged.library_clean h r)
        (by intros;contradiction) (Tagged.none_acc env) quiet run
      exact False.elim ((by decide : Tagged.allowed 109 "主人公死亡" ≠ true) (ok _ msg _ _ rfl _ _ rfl))

end Prior

end Joint.ModuleSupport.Delta
