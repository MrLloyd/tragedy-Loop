import Rules.ProgressAddress
import Rules.ProgressFollow
import Rules.EventProgressPack
import Rules.FriendlyProgress
import Rules.FriendlyProgressMove
import Rules.ProgressActs
import Rules.Agree
import Rules.AgreeForced
import Rules.FriendlyProgressAny
import Rules.FriendlyProgressTail
import Rules.EventProgressTrack

namespace Rule.Progress
open Machine Rule.Space Rule.Space.Cost Rule.Space.Safety

def firstPart := directKeys ++ ["后手放置","放置0","放置1","放置2"] ++
  ["轮前","字母","轮初强制","邪教","友好提交"] ++ tailKeys ++ returned ++ continued ++
  Event.Evidence.eventKeys ++ Friendly.Evidence.friendlyKeys

theorem reachable_first {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ firstPart) : Safety.Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  simp only [firstPart,List.mem_append] at keys
  rcases keys with ((((((ok|played)|opening)|daily)|ret)|cont)|event)|friendly
  · exact reachable_direct verified init reachable pc ok
  · exact Deal.Evidence.reachable_placement verified init reachable pc played
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at opening
    rcases opening with rfl|rfl|rfl|rfl|rfl
    · exact before verified full pc
    · exact draw_progress verified full pc
    · exact opening_progress verified full pc
    · exact cult_progress verified full pc
    · exact Deal.Evidence.reachable_follow verified init reachable pc
        (by unfold Deal.Evidence.followKeys; decide)
        (Friendly.Evidence.consistent_moves verified init reachable pc)
  · exact day_tails verified full pc daily
  · exact event_return verified full pc ret
  · exact event_continue verified full pc cont
  · exact Event.Evidence.reachable_event verified init reachable pc event
  · exact Friendly.Evidence.reachable_friendly verified init reachable pc friendly

def roundSubmits := ["方向提交","五提交","任意提交"]
def eventSubmits := (List.range 6).map (Event.address "七提交")
def proven := firstPart ++ Friendly.Evidence.extraKeys ++ roundSubmits ++ eventSubmits ++
  ["七续/6","五强制","五任意","九任意","任意步尾"]

theorem reachable_proven {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ proven) : Safety.Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  simp only [proven,List.mem_append] at keys
  rcases keys with (((prior|friend)|submits)|event)|other
  · exact reachable_first verified init reachable pc prior
  · exact Friendly.Evidence.reachable_extra verified init reachable pc friend
  · have present : k ∈ Deal.Evidence.followKeys := by
      have subset : roundSubmits ⊆ Deal.Evidence.followKeys := by decide
      exact subset submits
    exact Deal.Evidence.reachable_follow verified init reachable pc present
      (Agree.consistent_round_moves verified init reachable pc submits)
  · have present : k ∈ Deal.Evidence.followKeys := by
      have subset : eventSubmits ⊆ Deal.Evidence.followKeys := by decide +kernel
      exact subset event
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp event
    exact Deal.Evidence.reachable_follow verified init reachable pc present
      (Event.Evidence.reachable_moves init reachable pc (by
        rw [Event.catalogue_checked.2.2.2.2.1]
        exact List.mem_range.mp hi))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl|rfl|rfl|rfl|rfl
    · exact False.elim (Event.Evidence.unreachable_last init reachable pc)
    · exact force_progress verified full pc (Agree.table_positive verified init reachable pc)
    · exact optional_progress verified full pc (.inl rfl)
    · exact optional_progress verified full pc (.inr rfl)
    · exact Friendly.Evidence.any_progress verified init reachable pc

def pending := ["分流","整组推理","答题"]

def listedDest (a : Arc) : Bool :=
  match a.dest with
  | .jump k => (proven ++ pending).contains k
  | .done => true
  | .nested => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem coverage : Finale.roundGraph.all listedDest = true := by decide +kernel

theorem classified {c first s k}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k) : k ∈ proven ∨ k ∈ pending := by
  have tape := (Finale.round_prefix init reachable).1
  rw [pc] at tape
  rcases tape_incoming Finale.round_flat tape with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,incoming,_⟩
  · exact .inl (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  obtain ⟨edge,mem,_⟩ := List.mem_map.mp incoming
  obtain ⟨present,destination⟩ := List.mem_filter.mp mem
  have hit := List.all_eq_true.mp coverage edge present
  rw [listedDest,beq_iff_eq.mp destination] at hit
  exact List.mem_append.mp (List.contains_iff_mem.mp hit)

theorem cases_of_nonterminal {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (live : outcome s = none) :
    ∃ k, s.pc = pcAt k ∧ (k ∈ proven ∨ k ∈ pending) := by
  rcases (Finale.round_prefix init reachable).2 with ⟨k,pc⟩|⟨_,_,stop⟩
  · exact ⟨k,pc,classified init reachable pc⟩
  · simp [outcome,stop] at live

end Rule.Progress
