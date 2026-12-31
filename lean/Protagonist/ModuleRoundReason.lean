import Protagonist.ModuleRoundDebt

/-! 消费前任一真标记，必须回溯到上轮同一原史上的有效 310→311。
    允许后续写入，也允许空步，不用待授卡的最后一次可见时间替代来源。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}

open Origin.Track
variable {k : String} {c : Context}

def Reason (c : Context) (z : Seed) (cycle : Nat) :=
  (((z.m == "AHR" || z.m == "LL") && c.happened (cycle - 1) ["遗言"]) = true ∨
    (c.notifications.any fun r => r.prior.cycle + 1 == cycle && r.kind == "友好声明" &&
      r.msg.2.head? == some "AI") = true)

def Originates (root t : State) (c : Context) (z : Seed) : Prop :=
  ∀ ⦃s u n l env gate dest⦄, Track.Before root s u n l env gate dest →
    Reach program u t → ¬ Track.Stored NoWill s.now → Reason c z (loopN u + 1)

theorem reason (init : Flow.beginGame program extra j = .ok root)
    (causal : Originates root t c z)
    (prev : Reach program root u) (rest : Reach program u t)
    (pc : u.pc = pcAt k) (keep : k ∉ finalKeys)
    (grant : u.now.lookup "dueGrant" = some (.b true)) :
    Reason c z (register u k) := by
  induction prev generalizing k with
  | initial =>
    have empty : root.now.lookup "dueGrant" = some (.b false) :=
      initial_field init (by decide) (by decide +kernel) rfl
    rw [empty] at grant
    cases grant
  | @extend s u l prev edge ih =>
    obtain ⟨n,env,gate,dest,leg⟩ := transit Invariant.installed_verify init prev edge
    have after := follow (.extend .initial edge) rest
    obtain ⟨prior,used|⟨time,stable|commit⟩⟩ := transfer init prev leg pc keep
    · rw [used.2] at grant;cases grant
    · rw [leg.unchanged stable] at grant
      rw [←time]
      exact ih after leg.pc prior grant
    · rw [←time]
      obtain ⟨old,new,read,write,flag⟩ := earned_at init prev leg commit
      cases old with
      | true => exact ih after leg.pc prior read
      | false =>
        simp only [earns,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
          Bool.eq_false_iff] at commit
        have point := commit.1.1.1.1
        have outside : n.node.key ∉ startKeys :=
          fun mem => commit.1.1.1.2 (List.contains_iff_mem.mpr mem)
        rw [register,if_neg outside]
        obtain ⟨s₀,n₀,l₀,env₀,g₀,dest₀,h⟩ := Track.previous init prev leg.pc leg.mem point
        apply causal h after
        intro held
        obtain ⟨i,hi,key⟩ := h.key
        have blank : Batch (Column false) s.now := by
          refine selected h.actual.run h.actual.mem key hi held ⟨by decide,by decide⟩ ?_ (ignored _) ?_
          · intro lib snap env out read
            exact checked (by decide +kernel) read
          · intro ctx y rain
            exact checked (by decide +kernel) rain
        rw [flag false blank,Bool.and_false] at write
        rw [write] at grant
        cases grant

theorem step_reason (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (data : PhaseSection root t v.seat e s u x pre tail middle late)
    (ok : test e.start = true) (causal : Originates root t (observed t q v) z)
    (grant : s.now.lookup "dueGrant" = some (.b true)) :
    expectedDue (observed t q v) z e = true ∨ callSeen (observed t q v) e = true := by
  obtain ⟨_,_,_,act,_,pc,_,_,time,same,_⟩ := source init data.pre safe data.entry ok
  have after : Reach program x t := by
    rcases data.ending with ⟨_,_,eq⟩|⟨_,_,_,_,hop,rest,_⟩
    · rw [eq];exact .initial
    · obtain ⟨_,edge⟩ := hop.real
      exact follow (.extend .initial edge) rest
  have past := follow (.extend .initial act.edge) (follow data.walk.reach after)
  change Reason (observed t q v) z e.start.post.cycle
  rw [same,time]
  simpa only [register,if_pos (by decide : "复原" ∈ startKeys)] using
    reason init causal data.pre past pc (by decide) grant


end Joint.ModuleSupport.Delta.StartRound
