import Protagonist.ModuleIncidentZone
import Protagonist.ModuleRoundHolder

/-! Dusk.origin 直接在正式制作行求值。临时工？按临时工的制作行查，手下取本轮选择，其他角色沿制作行查初区。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Event Rule.Source Rule.Agree
variable {person zone : String}

def baseKey := E.cond (Event.actor.eq (Casting.card "临时工？")) (Casting.card "临时工") Event.actor
def baseLocations := collect "制作行" roster (.pair cardT (.opt areaT))
  ((Casting.v "制作行").first.pair (castOrigin (Casting.v "制作行")))
def baseSlot (g : Input) (a : String) : V :=
  let origin := if a == "手下" then none else g.roster.board.lookup a
  (origin.map (V.just ∘ V.key "区域")).getD (.null areaT)
def initialPair (g : Input) (a : String) : V × V := (.key "卡" a,baseSlot g a)

theorem locations_read (table : Real.Fields snap z g d) :
    eval lib snap env baseLocations = .ok (.many .seq (.pair cardT (.opt areaT))
      ((d.ns.map (initialPair g)).map (fun p => V.pair p.1 p.2))) := by
  rw [baseLocations,collect,List.map_map,List.map_eq_flatMap]
  apply flat_rows (field_now table.roster)
  intro x _ prev
  refine ⟨(V.pair (.key "卡" x) (baseSlot g x)).ty,?_⟩
  simp only [E.one,castOrigin,E.first,E.second,E.pair,eval.eq_5,eval.eq_4,Casting.v,eval.eq_2]
  rfl

def chooseBase (a : String) (prev : V) (row : V × V) :=
  if row.1 = .key "卡" a then row.2 else prev

theorem same_base (g : Input) (a : String) (xs : List String) :
    (xs.map (initialPair g)).foldl (chooseBase a) (baseSlot g a) = baseSlot g a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons]
    have held : chooseBase a (baseSlot g a) (initialPair g x) = baseSlot g a := by
      simp [chooseBase,initialPair];intro h;rw [h]
    rw [held,ih]

theorem initial_base (g : Input) {xs : List String} (mem : a ∈ xs) (prev : V) :
    (xs.map (initialPair g)).foldl (chooseBase a) prev = baseSlot g a := by
  induction xs generalizing prev with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl|more
    · rw [show chooseBase a prev (initialPair g a) = baseSlot g a from if_pos rfl]
      exact same_base g _ _
    exact ih more _

theorem actor_key (arg : eval lib snap env Event.actor = .ok (.key "卡" person)) :
    eval lib snap env baseKey = .ok (.key "卡" (Real.host person)) := by
  have eq := cmp arg (as_card (env:=env) lib snap "临时工？")
  rw [baseKey,Death.eval_cond eq,Real.host]
  split
  · exact as_card _ _ _
  exact arg

theorem select_origin (table : Real.Fields snap z g d)
    (arg : eval lib snap env Event.actor = .ok (.key "卡" person))
    (mem : Real.host person ∈ d.ns) :
    eval lib snap env (Deal.lookup "查初位" baseLocations baseKey (.lit (.null areaT))) =
      .ok (baseSlot g (Real.host person)) := by
  have init : eval lib snap env (.lit (.null areaT)) = .ok (.null areaT) := by rw [eval.eq_1];rfl
  rw [Deal.lookup,Death.eval_at_fold (locations_read table) init]
  exact (Ledger.lookup_fold (k:="查初位") (by decide) (actor_key arg)
    (by decide) (d.ns.map (initialPair g)) _).trans (congrArg Except.ok (initial_base g mem _))

theorem read_origin (table : Real.Fields snap z g d)
    (arg : eval lib snap env Event.actor = .ok (.key "卡" person))
    (mem : Real.host person ∈ d.ns) (hand : snap.now.lookup "henchman" = s.now.lookup "henchman")
    (chosen : InitialZone.Chosen g s (Real.host person) zone) :
    eval lib snap env (Dusk.origin Event.actor) = .ok (.key "区域" zone) := by
  have eq := cmp arg (as_card (env:=env) lib snap "手下")
  have value : eval lib snap env (E.cond (Event.actor.eq (Casting.card "手下")) (Casting.f "henchman")
      (Deal.lookup "查初位" baseLocations baseKey (.lit (.null areaT)))) =
      .ok (.just (.key "区域" zone)) := by
    rw [Death.eval_cond eq]
    split
    · rename_i yes
      have p := beq_iff_eq.mp yes
      subst person
      exact field_now (hand.trans (show s.now.lookup "henchman" = some (.just (.key "区域" zone)) from chosen))
    rename_i no
    have other : Real.host person ≠ "手下" := by
      unfold Real.host; split
      · decide
      exact fun t => no (beq_iff_eq.mpr t)
    rw [InitialZone.Chosen,if_neg other] at chosen
    rw [select_origin table arg mem,baseSlot,if_neg (by simpa),chosen];rfl
  have fallback : eval lib snap env (area "候场") = .ok (.key "区域" "候场") := by
    rw [area,E.key,eval.eq_1];rfl
  exact Death.eval_at_bin .getD value fallback

end Joint.ModuleSupport.Origin.Incident
