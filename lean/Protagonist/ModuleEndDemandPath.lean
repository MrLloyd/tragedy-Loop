import Protagonist.ModuleEndDemandWindow

/-! 仅在未登记主死要求的分支传递公告关系。无主死时失败要求均可回溯
    到同轮本席的一条公开失败；存在主死时，允许内部登记而不公告。 -/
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


def said (s : State) (a k : String) := ∃ b ∈ records {} 0 (visible s a),
  b.kind = k ∧ b.prior.cycle = loopN s

def informed (a : String) (s : State) := ¬demand s.now "主人公死亡" →
  ¬said s a "主人公死亡" ∧ (demand s.now "失败" → said s a "失败")

theorem path_informed (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (reach : Reach Round.program root t)
    (pc : t.pc = pcAt k) (inside : k ∉ outsideWindow) : informed a t := by
  have safe := intact_origin dec init
  apply in_window init.1 reach pc inside
  · intro s t n l ms prev act key pt time reset _
    have empty : t.now.lookup "demands" = some (.many .seq Casting.textT []) := Rule.Event.Evidence.cleared act.ran reset
    constructor
    · rintro ⟨b,mem,kind,whenAt⟩
      obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
      rw [act.rows] at mem
      have ok : HistoryAt.studied b := by simp [HistoryAt.studied,kind]
      rcases List.mem_append.mp mem with before|fresh
      · have early := HistoryAt.early init.1 safe prev seat (tr.pc.trans (congrArg pcAt key))
          (by decide) before ok
        exact Nat.ne_of_lt early (whenAt.trans time)
      · have note := HistoryAt.noted init.1 prev act fresh ok
        rw [HistoryAt.recordedAt,pt] at note; contradiction
    · simp [demand,Invariant.items,empty]
  · intro s t n l ms prev act reset stop time old none
    obtain ⟨before,quiet,complete⟩ := moves dec init prev act seat reset stop none
    obtain ⟨noHero,reported⟩ := old before
    constructor
    · rintro ⟨b,mem,kind,whenAt⟩
      rw [act.rows] at mem
      exact noHero ⟨b,(List.mem_append.mp mem).resolve_right (fun h => quiet b h kind),
        kind,whenAt.trans time⟩
    · intro failed
      rw [said,act.rows]
      rcases complete failed with was|⟨b,hit,kind⟩
      · obtain ⟨b,mem,key,whenAt⟩ := reported was
        exact ⟨_,List.mem_append_left _ mem,key,whenAt.trans time.symm⟩
      exact ⟨_,List.mem_append_right _ hit,kind,same_time init.1 safe seat prev act time hit⟩

def previous (c : Context) (e : Section) :=
  !(c.prior e "失败").isEmpty && (c.prior e "主人公死亡").isEmpty

theorem known_before (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS")
    (guard : previous (observed t q vis) e ≠ true) : priorLoss u.now = false := by
  by_cases yes : priorLoss u.now = true
  · simp only [priorLoss,Bool.and_eq_true,List.contains_iff_mem,
      Bool.not_eq_true',Bool.eq_false_iff] at yes
    obtain ⟨noHero,reported⟩ := path_informed dec init h.seat h.reach h.pc
      (by decide) (fun hit => yes.2 (List.contains_iff_mem.mpr hit))
    obtain ⟨b,mem,kind,whenAt⟩ := reported yes.1
    apply False.elim
    apply guard
    rw [previous,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq,List.isEmpty_iff,List.isEmpty_iff]
    refine ⟨?_,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    · intro none
      have hit := (HistoryAt.prior_iff h dec init arr other (k:="失败") (b:=b) (by decide)).mpr
        ⟨mem,kind,whenAt⟩
      rw [none] at hit; contradiction
    · intro b hit
      exact noHero ⟨b,(HistoryAt.prior_iff h dec init arr other (by decide)).mp hit⟩
  · exact Bool.eq_false_iff.mpr yes

end Prior

end Joint.ModuleSupport.Delta
