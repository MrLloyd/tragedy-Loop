import Protagonist.ModuleLetterHalt
import Protagonist.ModuleEvaluate

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

abbrev Index := String × Nat
def cell (z : Index) := atSeat z.1 z.2
def idOf (xs : List String) (z : Index) := xs[z.2]?.getD ""
def seatsOf (ys : List String) := V.many .seq Deal.seatT (ys.map (V.key "席"))
def ruleOff (x : List String) (k : String) :=
  x.contains (if k == "A" then "LL.R10" else if k == "B" then "LL.R11" else "LL.R8")
def excluded (x xs : List String) (blocked : Bool) :=
  if blocked then [] else (index.filter (fun z => ruleOff x (idOf xs z))).map Prod.fst
def qualified (x xs : List String) (blocked : Bool) :=
  ["0","1","2"].filter (! (excluded x xs blocked).contains ·)

variable {xs : List String} {z : Index} {arg : E}

theorem test_eq {a b : String} (read : eval lib snap env arg = .ok (.key "文本" a)) :
    eval lib snap env (arg.eq (txt b)) = .ok (.b (a == b)) := by
  rw [E.eq,eval.eq_5,read,txt,E.key,eval.eq_1]
  change Except.ok (V.b (V.key "文本" a == V.key "文本" b)) = _
  simp only [Except.ok.injEq,V.b.injEq]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem negate {x k} (h : eval lib snap env x = .ok (.b k)) :
    eval lib snap env (no x) = .ok (.b (!k)) := by rw [no,eval.eq_4,h];rfl

theorem false_eval : eval lib snap env (.b false) = .ok (.b false) := by rw [E.b,eval.eq_1]; rfl

theorem at_indexed {env lib snap} : eval lib snap env Finale.indexed =
    .ok (.many .seq (.pair Deal.seatT .nat) (index.map cell)) := by
  rw [Finale.indexed,eval.eq_1];rfl

def tags (g : Input) := (g.p.y::g.p.x).map (V.key "规则")
structure LetterFields (g : Input) (xs : List String) (snap : Snapshot) : Prop where
  ll : ModuleLL snap.now
  main : snap.now.lookup "y" = some (.key "规则" g.p.y)
  extra : snap.now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则")))
  draw : snap.now.lookup "letters" = some (Texts xs)
  order : xs ∈ Finale.orders.map Prod.snd

theorem LetterFields.tags_at (f : LetterFields g xs snap) (lib env) :
    eval lib snap env Casting.selected = .ok (.many .seq ruleT (tags g)) := by
  rw [Casting.selected,E.cat,E.one,eval.eq_5,eval.eq_4,field_now f.main,field_now f.extra];rfl

theorem LetterFields.active (f : LetterFields g xs snap) (lib env) :
    eval lib snap env (moduleIs "LL") = .ok (.b true) := by
  rw [moduleIs,E.eq,eval.eq_5,field_now f.ll,E.key,eval.eq_1]
  simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]

theorem latin_token (order : xs ∈ Finale.orders.map Prod.snd) (mem : z ∈ index) :
    idOf xs z ∈ ["A","B","C"] := by
  have all : (Finale.orders.map Prod.snd).all (fun row =>
      index.all fun entry => ["A","B","C"].contains (idOf row entry)) := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp all xs order) z mem)

theorem mask_formula (x : List String) (a : String) (ma : a ∈ ["A","B","C"]) :
    ((a == "A" && x.contains "LL.R10") ||
      (a == "B" && x.contains "LL.R11") ||
      (a == "C" && x.contains "LL.R8")) = ruleOff x a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ma
  rcases ma with rfl|rfl|rfl <;> simp +decide [ruleOff]

theorem LetterFields.test (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (m : z ∈ index) (name : env.lookup "席与号" = some (cell z)) :
    eval lib snap env exclusionTest = .ok (.b (ruleOff g.p.x (idOf xs z))) := by
  have input : eval lib snap env (v "席与号") = .ok (atSeat z.1 z.2) := by
    rw [v,eval.eq_2,name];rfl
  have letter := letter_of input f.draw
  have req (a k : String) (known : k ∈ sideKeys false) :
      eval lib snap env (both ((Finale.letterOf (v "席与号")).eq (txt a))
        (Casting.selected.has (rule k))) = .ok (.b (idOf xs z == a && g.p.x.contains k)) := by
    have useKey := picked_rule (g := g) (k := k) (f.tags_at lib env)
    rw [(sides_valid cast.legal).side_eval known] at useKey
    exact Real.and_eval (test_eq letter) useKey
  have e := Real.or_eval (req "A" "LL.R10" (by decide +kernel)) (Real.or_eval
    (req "B" "LL.R11" (by decide +kernel)) (Real.or_eval (req "C" "LL.R8" (by decide +kernel)) false_eval))
  rw [Bool.or_false,← Bool.or_assoc,mask_formula _ _ (latin_token f.order m)] at e
  exact e

theorem project {ys : List Index} {src}
    (read : eval lib snap env src = .ok (.many .seq (.pair Deal.seatT .nat) (ys.map cell))) (key : String) :
    eval lib snap env (fieldsOf key src Deal.seatT) = .ok (seatsOf (ys.map Prod.fst)) := by
  rw [seatsOf,List.map_map]
  refine Real.collect_eval read ?_
  intro x _ prev
  rw [E.first,eval.eq_4,v,eval.eq_2,List.lookup_cons,beq_self_eq_true key]
  rfl

theorem LetterFields.exclusions (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    {src : E} {stop : Bool} (offEval : eval lib snap env (Finale.suppressedAt src) = .ok (.b stop)) :
    eval lib snap env (Finale.excludedAt src) = .ok (seatsOf (excluded g.p.x xs stop)) := by
  have pass := Real.and_eval (f.active lib env) (negate offEval)
  rw [Finale.excludedAt,eval_cond pass,excluded]
  cases stop
  · simp only [Bool.not_false,Bool.and_self,if_true,Bool.false_eq_true,if_false]
    refine project (keep_eval (by decide) at_indexed ?_ (by intros;rfl)) _
    exact fun z m _ => f.test cast m rfl
  · rw [if_neg (by decide),if_pos rfl,E.empty,eval.eq_1]
    rfl

end Joint.ModuleSupport.Letters
