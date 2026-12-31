import Protagonist.ModuleRoundPrepare
import Protagonist.ModuleEventSteady

/-! 读取遗言首段。直接证明第 0 段必命中固定结果，明确排除缺段和空行回退。 -/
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
variable {title key actor note : String} {out : V}

open Rule.Source

variable {silver : Bool}
def fixedColumn (silver : Bool) (x : V) :=
  if silver then Track.Column x 9 (.b true) else Column true x
def payload (silver : Bool) (x : V) := fixedColumn silver x ∧
  ∃ a b rest, x = .pair a (.pair b (.pair (.many .seq locT []) rest))
def component (silver : Bool) (x : V) := ∃ y, payload silver y ∧ x =
  .pair (.pair (.many .seq Deal.seatT []) (.many .seq Casting.textT [])) y

variable {xs : List V}
theorem index_of_fixed (all : ∀ y ∈ xs, firstFixed silver y)
    (held : snap.now.lookup "eventTracks" = some (.many .seq Event.planT xs))
    (index : eval lib snap env Event.slot = .ok (.n i)) (inside : i < xs.length) :
    ∃ key, directKey silver key ∧ eval lib snap env Event.ordinal = .ok (Event.stageV (key,0)) := by
  obtain ⟨k,rest,yes,eq⟩ := all _ (List.getElem_mem inside)
  have get : eval lib snap env Event.tracks = .ok (.many .seq Event.planT xs) := field_now held
  have none : eval lib snap env Event.noPlan = .ok (Event.planV []) := by rw [Event.noPlan,E.empty,eval];rfl
  have one : eval lib snap env Event.track = .ok (xs[i]?.getD (Event.planV [])) := Event.index_exact get index none
  rw [List.getElem?_eq_getElem inside,Option.getD_some,eq] at one
  refine ⟨k,yes,?_⟩
  simp only [Event.ordinal,Event.head,Casting.get,nth,E.n,E.pair,Event.missing,
      Casting.event,E.key,eval,one];rfl

theorem takes_fixed {id : String} {rs : List Event.Recipe}
    (hit : rs.any fun r => r.keys.contains key)
    (known : rs.all fun r => !r.keys.contains key || (r.formulae.head?.map Formula.key == some id))
    (read : eval lib snap env Event.ordinal = .ok (Event.stageV (key,0)))
    (run : eval lib snap env (Track.route rs) = .ok out) :
    eval lib snap env (.call id Event.slot) = .ok out := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    have code : eval lib snap env Event.ordinal.first = .ok (.key "事件" key) := by
      rw [E.first,eval.eq_4,read];rfl
    rw [Track.route,List.foldr_cons,Event.test,Death.eval_cond (in_list code r.keys)] at run
    rw [List.any_cons] at hit
    rw [List.all_cons,Bool.and_eq_true] at known; obtain ⟨here,more⟩ := known
    split at run
    · rename_i yes
      rw [yes,Bool.not_true,Bool.false_or,beq_iff_eq] at here
      cases fs : r.formulae with
      | nil => rw [fs] at here; contradiction
      | cons entry tail =>
        simp only [fs,List.head?_cons,Option.map_some,Option.some.injEq] at here
        have chosen : entry.key = id := Option.some.inj here
        have first : eval lib snap env (Event.ordinal.second.eq (.n 0)) = .ok (.b true) := by
          rw [E.eq,eval.eq_5,E.second,eval.eq_4,read,E.n,eval.eq_1]
          change Except.ok (V.b (V.n 0 == .n 0)) = _
          rw [beq_self_eq_true]
        rw [fs,Track.choices,List.zipIdx_cons,List.foldr_cons] at run
        rw [Death.eval_cond first,if_pos rfl,chosen] at run; exact run
    · rename_i miss
      exact ih ((Bool.or_eq_true_iff.mp hit).resolve_left miss) more run

def bodyName (silver : Bool) := if silver then "G8.银色子弹/1" else "G8.遗言/1"
def willBody := Event.fixed {deaths := Event.request Event.actor,grant := .b true}

def fixedImpact (silver : Bool) : Event.Impact :=
  if silver then {evening := .b true} else {deaths := Event.request Event.actor,grant := .b true}
def fixedBody (silver : Bool) := Event.fixed (fixedImpact silver)

theorem single_fixed (will : directKey silver key)
    (read : eval stageLib snap env Event.ordinal = .ok (Event.stageV (key,0)))
    (run : eval stageLib snap env Event.atStage.body = .ok out) :
    ∃ t x, out = .many .seq t [x] ∧ component silver x := by
  have cases' : (silver = false ∧ Will key) ∨ (silver = true ∧ key = "MC.E11") := by
    cases silver
    · exact .inl ⟨rfl,will⟩
    · exact .inr ⟨rfl,will⟩
  have active := takes_fixed (rs := Event.recipes) (id:=bodyName silver)
    (by rcases cases' with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
    (by rcases cases' with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel) read run
  have link : Linked stageLib (bodyName silver) "当事序"
      (Rule.Joint.optionalEmpty (fixedBody silver) Event.idle) := by
    cases silver <;> exact ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨entry,tail,hit,_,body⟩ := link
  obtain ⟨_,_,made⟩ := called_value hit active
  rw [body,Rule.Joint.optionalEmpty,eval.eq_7] at made
  obtain ⟨result,raw,test⟩ := ok_bind made
  obtain ⟨x,row,rfl⟩ := Event.Bound.one_result raw
  have notEmpty : ∀ lib snap env, eval lib snap
      (("参数列",V.many .seq x.ty [x])::env) (empty (Casting.v "参数列")) = .ok (.b false) := by
    intros;rw [empty,E.eq,eval.eq_5,E.size,eval.eq_4,Casting.v,eval.eq_2,E.n,eval.eq_1]
    change Except.ok (V.b (V.n 1 == .n 0)) = _
    simp
  rw [Death.eval_cond (notEmpty ..),if_neg (by decide),Casting.v,eval.eq_2] at test
  cases test
  refine ⟨_,_,rfl,?_⟩
  obtain ⟨_,p,zero,data,rfl⟩ := Event.Routes.pair_run row
  simp only [E.pair,E.empty,eval.eq_5,eval.eq_1] at zero
  cases zero
  refine ⟨p,⟨?_,?_⟩,rfl⟩
  · cases silver
    · have marked := checked (term := willBody) (bit := true) (ds := KeyImpact.rowPath)
        (by decide +kernel) raw
      exact marked _ ⟨_,_,_,rfl,List.mem_cons_self ..⟩ _ _ rfl
    · change eval _ _ _ (Event.Impact.data {evening := .b true}) = .ok p at data
      unfold Event.Impact.data at data
      exact Track.column_of (j:=9) (e:=.b true) data rfl (by rw [E.b,eval.eq_1];rfl)
  change eval _ _ _ (fixedImpact silver).data = .ok p at data
  unfold Event.Impact.data at data
  obtain ⟨a,_,_,right1,rfl⟩ := Event.Routes.pair_run data
  obtain ⟨b,_,_,right2,rfl⟩ := Event.Routes.pair_run right1
  obtain ⟨_,r,move,_,rfl⟩ := Event.Routes.pair_run right2
  change eval _ _ _ (fixedImpact silver).moves = _ at move
  rw [show (fixedImpact silver).moves = Event.noLoc by cases silver <;> rfl] at move
  rw [Event.noLoc,E.empty,eval.eq_1] at move
  cases move
  exact ⟨a,b,r,rfl⟩


end Joint.ModuleSupport.Delta.StartRound
