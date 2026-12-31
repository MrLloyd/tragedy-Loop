import Protagonist.ModuleRoundMeter
import Protagonist.ModuleLetterEntities

/-! 轮初强制步可读取的同一张生者表、上轮死亡清单、主副线与复原读盘。 -/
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


def persons (xs : List String) := V.many .seq cardT (xs.map (V.key "卡"))
def mainSides (g : Input) := (g.p.y :: g.p.x).map (V.key "规则")

structure OpenInputs (g : Input) (e : Section) (snap : Snapshot) (xs : List String) : Prop where
  prev : Prev e.start.prior e.start.post.cycle snap
  positive : 0 < e.start.post.cycle
  live : ∀ env, eval program.library snap env Deal.live = .ok (persons xs)
  same : xs.Perm e.start.post.living
  distinct : xs.Nodup
  valid : ∀ a ∈ xs, a ∈ characterNames
  side : ∃ m, Sides m g.p
  plan : ∀ lib env, eval lib snap env Casting.selected = .ok (.many .seq ruleT (mainSides g))
  extra : snap.now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则")))

theorem open_inputs (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) :
    ∃ xs, OpenInputs g e (Rule.Source.view (snapshot u)) xs := by
  have read : ∀ k ∈ boardKeys, (Rule.Source.view (snapshot u)).now.lookup k = u.now.lookup k := by
    intro k m
    obtain ⟨_,grant⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp available k (List.mem_append_right _ m))
    exact visible_lookup grant _
  have board := board_at dec init b.reset.after b.next (by decide) (by decide) b.seat read
  have link : Ledger.LiveLink program.library := ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨xs,live,same⟩ := board.people init b.reset.after link []
  rw [← b.face.after] at same
  refine ⟨xs,sheet_prior init.1 (intact_origin dec init) b (.inl rfl),?_,?_,same,?_,?_,
    ⟨_,sides_actual dec init⟩,Letters.selected_rules board,board.extra⟩
  · rw [b.cycle]
    exact (reachable_clock Invariant.installed_verify init.1 b.reset.1).1
  · intro ctx
    rw [Deal.live,unit_call link] at live ⊢
    exact live
  · refine same.symm.nodup_iff.mp ?_
    rw [b.face.after]
    exact List.Pairwise.filter _ board.sites.placeKeys
  · intro c mem
    have ok := same.subset mem
    rw [b.face.after] at ok
    exact listed dec init (board.sites.listed dec init b.reset.after |>.active ok)

def priorCard (e : Section) (c : String) :=
  1 < e.start.post.cycle && e.start.prior.dead.contains c

def survivors := Casting.keep "上轮死亡" Deal.live cardT ((f "prevDead").has (Casting.v "上轮死亡"))

variable {xs : List String}
theorem OpenInputs.back (h : OpenInputs g e snap xs) :
    eval program.library snap env survivors = .ok (persons (xs.filter (priorCard e))) := by
  apply keep_eval (pack := V.key "卡") (xs:=xs) (f := priorCard e) (by decide) (h.live env) _ (by intros;rfl)
  intro c _ vs
  let ctx := ("上轮死亡",V.key "卡" c)::("累计." ++ "上轮死亡",V.many .seq cardT vs)::env
  have arg : eval program.library snap ctx (Casting.v "上轮死亡") = .ok (.key "卡" c) := by
    rw [Casting.v,eval.eq_2];rfl
  by_cases old : 1 < e.start.post.cycle
  · obtain ⟨_,prior⟩ := h.prev.later old
    rw [priorCard,decide_eq_true old,Bool.true_and]
    exact prior.dead_mem arg
  · have positive := h.positive
    have empty := h.prev.first (by omega)
    rw [priorCard,decide_eq_false old,Bool.false_and,iter,E.has,eval_at_bin _
      (field_now empty) arg]
    rfl

def attachedRules := ["MZ.R1","MZ.R11"]
def rulesAt (g : Input) := attachedRules.filter fun k => (mainSides g).contains (.key "规则" k)
def selectedMz := Casting.keep "附身源" (klist "规则" attachedRules) ruleT
  (Casting.selected.has (Casting.v "附身源"))

theorem OpenInputs.rules (h : OpenInputs g e snap xs) :
    eval program.library snap env selectedMz = .ok (.many .seq ruleT ((rulesAt g).map (V.key "规则"))) := by
  refine keep_eval (pack := V.key "规则") (xs := attachedRules)
    (f := fun k => (mainSides g).contains (.key "规则" k))
    (by decide) (by rw [klist,eval.eq_1];rfl) ?_ (by intros;rfl)
  intro c _ vs
  rw [iter,E.has,eval.eq_5,h.plan,Casting.v,eval.eq_2]
  rfl

def attachArgs (key c : String) := V.many .seq Casting.textT [.key "文本" key,.key "文本" c]
def deathRows (g : Input) (e : Section) (xs : List String) :=
  (rulesAt g).flatMap fun k => (xs.filter (priorCard e)).map (attachArgs k)

theorem OpenInputs.follow (h : OpenInputs g e snap xs) :
    eval program.library snap env followDeath =
      .ok (.many .seq (seqT Casting.textT) (deathRows g e xs)) := by
  apply flat_eval (xs := rulesAt g)
    (emit := fun k => (xs.filter (priorCard e)).map (attachArgs k)) (by decide) h.rules
  intro k _ vs
  apply collect_eval (out := attachArgs k) h.back
  intro c _ acc
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.empty,E.one,Deal.text,Casting.v,
    eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1]
  rfl

end Joint.ModuleSupport.Delta.StartRound
