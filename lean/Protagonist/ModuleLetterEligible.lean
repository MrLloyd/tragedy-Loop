import Protagonist.ModuleLetterSeats

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

variable {xs : List String} {stop : Bool}
def oldExclusion := after qualifiedLib "LL.背叛"

theorem seat_in {source item a ys}
    (src : eval lib snap env source = .ok (seatsOf ys))
    (who : eval lib snap env item = .ok (.key "席" a)) :
    eval lib snap env (source.has item) = .ok (.b (ys.contains a)) := by
  rw [E.has,eval_at_bin _ src who]
  simp only [Binary.apply,seatsOf,Except.ok.injEq,V.b.injEq]
  exact Bool.eq_iff_iff.mpr (by simp)

def Frozen (snap : Snapshot) (stop : Bool) :=
  eval oldExclusion snap [("_单位",.b true)] Finale.suppressed = .ok (.b stop)

theorem LetterFields.freeze (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    {ys : List String}
    (read : snap.now.lookup "finaleRecords" = some (.many .seq Finale.recordT (ys.map (entry s g d p))))
    (same : ∀ a, a ∈ ys ↔ a ∈ qualificationNames g.names) :
    Frozen snap (off s g d p) :=
  suppressed cast (f.tags_at _ _) (field_now read) same

theorem LetterFields.excluded_at (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (saved : Frozen snap stop) (env : Row) :
    eval qualifiedLib snap env (expr "LL.背叛") = .ok (seatsOf (excluded g.p.x xs stop)) := by
  rw [unit_call qualify_links.2]
  exact f.exclusions cast (src := Casting.f "finaleRecords") saved

theorem LetterFields.allow (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (saved : Frozen snap stop) (env : Row) :
    eval Round.program.library snap env Round.eligibility =
      .ok (seatsOf (qualified g.p.x xs stop)) := by
  rw [Round.eligibility,unit_call qualify_links.1]
  have src : eval qualifiedLib snap [("_单位",.b true)] Finale.heroes =
      .ok (seatsOf ["0","1","2"]) := by rw [Finale.heroes,klist,eval.eq_1];rfl
  change eval qualifiedLib _ _ _ = _
  refine keep_eval (by decide) src ?_ (by intros; rfl)
  intro a mem prev
  refine negate (seat_in (f.excluded_at cast saved _) ?_)
  rw [v,eval.eq_2];rfl

def atC (xs allowed : List String) (z : Index) :=
  idOf xs z == "C" && !(allowed.contains z.1)

def cTest :=
  both ((Finale.letterOf (v "席与号")).eq (txt "C")) (no (Round.eligibility.has (v "席与号").first))

theorem LetterFields.c_read (f : LetterFields g xs snap)
    {allowed : List String}
    (ready : ∀ env, eval Round.program.library snap env Round.eligibility = .ok (seatsOf allowed))
    (env : Row) :
    eval Round.program.library snap env (anyOf "席与号" Finale.indexed cTest) =
      .ok (.b (index.any (atC xs allowed))) := by
  let test := fun x : V => match x with
    | .pair (.key _ a) (.n i) => atC xs allowed (a,i)
    | _ => false
  suffices e : eval Round.program.library snap env (anyOf "席与号" Finale.indexed cTest) =
      .ok (.b ((index.map cell).any test)) from e
  refine any_of (name := "席与号") (by decide) at_indexed test ?_
  intro x m
  obtain ⟨⟨a,i⟩,_,rfl⟩ := List.mem_map.mp m
  let ctx := ("席与号",atSeat a i)::("累计.席与号",V.b false)::env
  have arg : eval Round.program.library snap ctx (v "席与号") = .ok (atSeat a i) := by rw [v,eval.eq_2];rfl
  have seat : eval Round.program.library snap ctx (v "席与号").first = .ok (.key "席" a) := by
    rw [E.first,eval.eq_4,arg];rfl
  exact Real.and_eval (test_eq (letter_of arg f.draw)) (negate (seat_in (ready ctx) seat))

end Joint.ModuleSupport.Letters
