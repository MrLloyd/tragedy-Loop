import Protagonist.ModuleEndMzStep

/-! MZ.R3：轮内逐边等价传至 80。按身份而非卡名作存在量词，
    重复公告、死亡、提前结算都无需去重或假定唯一揭示。 -/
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


namespace MzReport
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round Notice


def recorded (a k : String) (s : State) := written s k ↔
  ∃ b ∈ records {} 0 (visible s a), seen b k ∧ b.prior.cycle = loopN s

theorem journal (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (reach : Reach program root u)
    (pc : u.pc = pcAt "轮末") (member : k ∈ permitted) : recorded a k u := by
  have safe := intact_origin dec init
  apply Prior.in_window init.1 reach pc (by decide)
  · intro s t n l ms prev act key pt time _
    obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
    have check : program.nodes.all (fun n => n.key != "复原" ||
      preReset n "revealed" (.many .seq (.pair cardT roleT) [])) := by decide +kernel
    have q := List.all_eq_true.mp check _ tr.mem
    simp only [key,bne_self_eq_false,Bool.false_or] at q
    have empty := Rule.Event.Evidence.cleared act.ran q
    rw [recorded,act.rows]
    constructor
    · simp [written,Invariant.items,empty]
    · rintro ⟨b,mem,⟨kind,_⟩,whenAt⟩
      have ok : HistoryAt.studied b := by simp [HistoryAt.studied,kind]
      rcases List.mem_append.mp mem with before|fresh
      · have early := HistoryAt.early init.1 safe prev seat (tr.pc.trans (congrArg pcAt key))
          (by decide) before ok
        exact False.elim (Nat.ne_of_lt early (whenAt.trans time))
      · have note := HistoryAt.noted init.1 prev act fresh ok
        rw [HistoryAt.recordedAt,pt] at note; contradiction
  · intro s t n l ms prev act reset stop time ih
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
    have relation := actual init.1 prev h act.ran seat member reset stop
    rw [recorded] at ih
    rw [changedAt,ih,receipt_iff init.1 prev h] at relation
    rw [recorded,act.rows,relation]
    constructor
    · rintro (⟨b,m,y,z⟩|⟨b,m,y⟩)
      · exact ⟨b,List.mem_append_left _ m,y,z.trans time.symm⟩
      · exact ⟨b,List.mem_append_right _ m,y,Prior.same_time init.1 safe seat prev act time m⟩
    · rintro ⟨b,m,y,z⟩
      rcases List.mem_append.mp m with before|fresh
      · exact .inl ⟨_,before,y,z.trans time⟩
      · exact .inr ⟨_,fresh,y⟩

def choose : V → Bool
  | .pair _ (.key _ k) => permitted.contains k
  | _ => false
def checkMz := anyOf "明示" (f "revealed") ((klist "身份" permitted).has (v "明示").second)

theorem tested (h : AtEnd root a e u env raw old)
    (init : Start q (d.json r g) root) :
    RuleHit u "MZ.R3" ↔ ∃ k ∈ permitted, written u k := by
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init.1 h.reach).1.1 "revealed" _ rfl
  obtain ⟨rows,rfl,typed⟩ := typed_many ty
  change u.now.lookup "revealed" = some (.many .seq (.pair cardT roleT) rows) at read
  have see : (Rule.Progress.view 80 u).now.lookup "revealed" = some (.many .seq (.pair cardT roleT) rows) :=
    (window (by rfl)).trans read
  have test : testsFor "MZ.R3" = [checkMz] := by rw [literals];rfl
  have run : eval judgements (Rule.Progress.view 80 u) (keyed "MZ.R3") checkMz = .ok (.b (rows.any choose)) := by
    refine any_of (by decide) (field_now see) _ ?_
    intro p mem
    obtain ⟨x,y,rfl,_,type⟩ := typed_pair (typed _ mem)
    obtain ⟨k,rfl⟩ := typed_key type
    have eq : (permitted.map (V.key "身份")).contains (V.key "身份" k) = permitted.contains k := by
      apply Bool.eq_iff_iff.mpr
      simp [List.contains_iff_mem]
    simp only [choose,←eq]
    rw [iter,E.has,eval.eq_5,klist,eval.eq_1,E.second,eval.eq_4,v,eval.eq_2];rfl
  rw [hit_bool test run,List.any_eq_true]
  simp only [written,Invariant.items,read]
  constructor
  · rintro ⟨p,mem,hit⟩
    obtain ⟨x,y,rfl,_,type⟩ := typed_pair (typed _ mem)
    obtain ⟨k,rfl⟩ := typed_key type
    exact ⟨k,List.contains_iff_mem.mp hit,x,mem⟩
  · rintro ⟨k,mem,p,inside⟩
    exact ⟨_,inside,List.contains_iff_mem.mpr mem⟩

theorem complete (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS") :
    Matches u (observed t q vis) r g d e "MZ.R3" := by
  refine match_public (b:=((observed t q vis).prior e "揭示").any (fun r =>
    r.msg.2[1]?.any permitted.contains)) rfl rfl ?_
  rw [tested h init,List.any_eq_true]
  constructor
  · rintro ⟨k,mem,yes⟩
    obtain ⟨b,m,⟨kind,role⟩,time⟩ := (journal dec init h.seat h.reach h.pc mem).mp yes
    exact ⟨b,(HistoryAt.prior_iff h dec init arr other (by decide)).mpr ⟨m,kind,time⟩,by
      rw [role];exact List.contains_iff_mem.mpr mem⟩
  · rintro ⟨b,m,yes⟩
    obtain ⟨hit,kind,time⟩ := (HistoryAt.prior_iff h dec init arr other (by decide)).mp m
    cases role : b.msg.2[1]? with
    | none => rw [role] at yes;contradiction
    | some k =>
      rw [role] at yes
      have mem : k ∈ permitted := List.contains_iff_mem.mp yes
      exact ⟨k,mem,(journal dec init h.seat h.reach h.pc mem).mpr ⟨b,hit,⟨kind,role⟩,time⟩⟩

end MzReport

end Joint.ModuleSupport.Delta
