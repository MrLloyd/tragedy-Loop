import Protagonist.ModuleRoundBoards
import Protagonist.ModuleRoundInitial
import Protagonist.ModuleRoundGrants

/-! G6 全段反查。完整段检查强制效果，未完整段只检查已有授予和实际附身。 -/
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
open Real Rule.Death
variable {y w : State} {k : String}

variable {aKey zone person : String} {tableRow actor : V}


theorem start_complete {vs : List Joint.View} {ls : List Label}
    (cols : q.target = v :: vs) (dec : Decoded z g cap i d)
    (init : Start q (d.json z g) root) (run : replay program root ls = .ok t)
    (hit : exactView q.target t = true) (other : q.header.m ≠ "FS")
    (mem : e ∈ (observed t q v).starts) :
    Origins.StartOK (observed t q v) (exactScope z g d) e := by
  have grant := grant_complete cols dec init run hit other mem
  obtain ⟨s,u,x,_,_,_,_,data,_⟩ := current dec init (replay_reach run) other mem
  have safe := intact_origin dec init
  have ok := valid other mem
  have b := sheet init.1 safe data ok
  have sync := Supplies.reachable init.1 data.endAt b.seat safe
  suffices (if e.exit.isNone then True else Origins.InitialOK (exactScope z g d) e = true) ∧
      BoardsOK (observed t q v) (exactScope z g d) e (Received x v.seat) by
    unfold Origins.StartOK
    dsimp only
    rw [show (e.body.getLast?.map (·.post)).getD e.start.post = _ from data.last]
    exact ⟨⟨⟨grant,this.1⟩,this.2.1⟩,this.2.2⟩
  rcases opening_cases init.1 safe data ok with ⟨noExit,early⟩|⟨y,w,first,second,later⟩
  · obtain ⟨size,empty⟩ := reset_attach init.1 b.reset
    have kept : x.now.lookup "attached" = u.now.lookup "attached" := by
      rcases early with same|first
      · rw [same]
      · exact first.eq init.1 "attached" (by decide +kernel)
    have raw : Placed x.now size none [] := by
      simpa [Placed,basePlaces,locationsOf] using kept.trans empty
    exact ⟨by simp [noExit],boards_checked sync (jobs:=[]) ⟨by simp,by simp⟩ raw (by simp)⟩
  obtain ⟨size,pick,chosen,base⟩ := initial_places dec init b first second
  obtain ⟨jobs,distinct,placed⟩ := accounts dec init data b first second later other base
  refine ⟨?_,boards_checked sync distinct placed (chosen_name dec init b chosen)⟩
  split
  · trivial
  · exact initial_condition dec init data b first second later chosen placed distinct.boards


end Joint.ModuleSupport.Delta.StartRound
