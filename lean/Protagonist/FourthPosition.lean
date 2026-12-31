import Protagonist.FourthPermit
import Protagonist.ScheduleRecovery

namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : Session} {q : Query} {p : Plan} {v : Joint.View} {vs : Target}
  {j : Json} {root x : State} {ls : List Label} {cap i : Nat} {o : Origin}

/-! 从新开或追加后的一版起点出发，按生产时钟给出每个 H/F 地址的真实出队。
    上一版已越过的数字由本版复核队列供应，保留旧页与新页的不同来源。 -/

def Scheduled (s : Session) (page : Recheck) :=
  page ∈ s.recovery ∨ (page.origin = s.origin ∧ s.turn ≤ page.turn)

def WholeVersion (s : Session) := ∀ n, Scheduled s ⟨s.origin,n⟩

theorem whole_fresh (fresh : ScheduleProtocol.Fresh s) : WholeVersion s :=
  fun _ => .inr ⟨rfl,by rw [fresh.turn];exact Nat.zero_le _⟩

theorem whole_resumed (app : s.resume t = .ok u) : WholeVersion u := by
  obtain ⟨turn,_,_,_,pending,org,_⟩ := resume_recovery app
  intro n
  by_cases before : n < s.turn
  · left
    rw [pending,org]
    exact List.mem_of_getElem? (recover_new s t before)
  exact .inr ⟨rfl,by change u.turn ≤ n;omega⟩

def AtWork (s : Session) (page : Recheck) (n : Nat) (v : Session) (pos : StepReuse.Address) :=
  s.advance n = .ok v ∧ Ready v ∧ v.plan = s.plan ∧ Next v page pos

theorem head_of_pending {page : Recheck} (first : s.pending[0]? = some (.inr page)) :
    Next s page (recheckAddress page s.table.consumed) := by
  cases a : s.prior with
  | cons => simp [pending,a] at first
  | nil =>
    cases b : s.recovery with
    | nil => simp [pending,a,b] at first
    | cons x xs =>
      simp [pending,a,b] at first
      subst x
      exact ⟨a,.inl ⟨_,b,rfl⟩⟩

theorem scheduled_next (h : Ready s) (ok : s.reason = none) {page : Recheck}
    (offered : Scheduled s page) :
    ∃ n v pos, AtWork s page n v pos := by
  rcases offered with prior|⟨same,later⟩
  · obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp prior
    obtain ⟨v,run,next,_,plan⟩ := h.inside ok (s.prior.length + i)
    refine ⟨_,v,_,run,next,plan,head_of_pending ?_⟩
    rw [(advance_paid run).pending,List.getElem?_drop,Nat.add_zero]
    exact pending_head s _ _ atIndex
  let n := s.backlog + (page.turn - s.turn)
  obtain ⟨v,run,next,_,plan⟩ := h.inside ok n
  have paid := advance_paid run
  have turn : v.turn = page.turn := by rw [paid.turn];unfold n;omega
  have total : v.backlog = 0 := by rw [paid.left];unfold n;omega
  have no : v.prior = [] ∧ v.recovery = [] := by simpa [backlog] using total
  exact ⟨n,v,originalAddress v.turn,run,next,plan,no.1,.inr
    ⟨no.2,by rw [paid.origin,turn,←same],rfl⟩⟩

def whenAt (a : Address) (hint : Bool) :=
  if hint then 3*a.page else 3*(tri (a.cap+a.page)+a.page)+1

theorem scheduled_axis (o : Origin) (a : Address) (hint : Bool) (low : hint = true → a.cap = 0) :
    (whenAt a hint) % 3 ≠ 2 ∧ axis ⟨o,whenAt a hint⟩ = a := by
  cases hint
  · simp only [axis,whenAt,Bool.false_eq_true,↓reduceIte]
    refine ⟨by omega,?_⟩
    rw [if_neg (by simp only [beq_iff_eq];omega),show (3*(tri (a.cap+a.page)+a.page)+1) / 3 =
      tri (a.cap+a.page)+a.page by omega, fair]
  · simp only [axis,whenAt,↓reduceIte]
    refine ⟨by omega,?_⟩
    rw [if_pos (by simp only [beq_iff_eq];omega),show 3*a.page / 3 = a.page by omega,← low rfl]

end Joint.Fourth
