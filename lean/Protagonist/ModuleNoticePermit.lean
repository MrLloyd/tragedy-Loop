import Protagonist.ModuleNoticeSent

/-! 第五阶段公开声明直接取自选中菜单。授权无视、医生和上位存在的阈值在同一卡同一盘上成立。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


def CanDeclare (c : Scope) (p : Panel) (a ix : String) (base : Slot) : Bool :=
  let flags := c.ignores p a (c.current p a base)
  let own := ix == "1" && ((a == "医生" && decide (2 ≤ p.friendly a)) ||
    (a == "上位存在" && decide (1 ≤ p.friendly a)))
  flags.2.2 || (flags.1 && own)

theorem five_permission (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s)
    (b : Board seed g d s.now p (Source.view (snapshot s))) {label value}
    (o : Gift.Origin offersLib (Source.view (snapshot s)) fiveArg label value)
    (actor : o.a = V.key "卡" a) (mem : Real.host a ∈ g.names) :
    CanDeclare (exactScope seed g d) p a (toString (o.i+1)) (Real.slot g d a) = true := by
  have approval := (and_yes o.permitted).2
  have blank : eval offersLib (Source.view (snapshot s)) o.facts (present userVar.second) =
      .ok (.b false) := by
    rw [present,eval.eq_4,E.second,eval.eq_4,o.request]
    rfl
  have master : eval offersLib (Source.view (snapshot s)) o.facts (isJ userVar.first) =
      .ok (.b true) := by
    rw [isJ,E.eq,eval.eq_5,E.first,eval.eq_4,o.request,seat,E.key,eval.eq_1]
    simp [fiveArg,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  rw [Death.eval_cond blank,if_neg (by decide : false ≠ true),Friendly.authorized,
    Death.eval_cond master,if_pos rfl,eval.eq_7] at approval
  obtain ⟨flags,run,decision⟩ := ok_bind approval
  have first : eval offersLib (Source.view (snapshot s)) o.facts keyVar.first = .ok (.key "卡" a) := by
    rw [E.first,eval.eq_4,o.current,keyAt,actor];rfl
  obtain ⟨yes,force,puppet,rfl,on,locked⟩ := flag_call dec init pre b (show FlagLink offersLib from rfl) mem first run
  rw [CanDeclare]
  apply Bool.or_eq_true_iff.mpr
  rcases Plot.either_bit decision with left|right
  · apply Or.inl
    apply locked
    have hit := (and_yes left).1
    simp only [E.second,eval.eq_4,v,eval.eq_2] at hit
    exact Except.ok.inj hit
  apply Or.inr
  have use := (and_yes right).1
  simp only [E.first,eval.eq_4,v,eval.eq_2] at use
  refine Bool.and_eq_true_iff.mpr ⟨on (Except.ok.inj use),?_⟩
  let env := ("授权标志",yes.pair (force.pair puppet)) :: o.facts
  have actual : eval offersLib (Source.view (snapshot s)) env keyVar =
      .ok (keyAt (.key "卡" a) o.i) := by
    simpa only [env,actor,keyVar,actorVar,idxVar,inc,E.pair,E.first,v,eval.eq_5,eval.eq_4,eval.eq_2,
      E.n,eval.eq_1,List.lookup_cons,beq_iff_eq,String.reduceEq,↓reduceIte] using o.current
  have who : eval offersLib (Source.view (snapshot s)) env keyVar.first = .ok (.key "卡" a) := by
    rw [E.first,eval.eq_4,actual];rfl
  have count := b.friendly (Real.listed dec init mem) (by decide) who
  rcases Plot.either_bit (and_yes right).2 with doc|sup
  · obtain ⟨x,y⟩ := and_yes doc
    have pos := V.pair.inj (Plot.has_key actual x)
    have name := (V.key.inj pos.1).2
    have num := V.n.inj pos.2
    rw [Real.enough count] at y
    have truth := V.b.inj (Except.ok.inj y)
    rw [num,truth,name,beq_self_eq_true,Bool.true_and,Bool.true_or]
    rfl
  · obtain ⟨x,y⟩ := and_yes sup
    have pos := V.pair.inj (Plot.has_key actual x)
    have name := (V.key.inj pos.1).2
    have num := V.n.inj pos.2
    rw [Real.enough count] at y
    have truth := V.b.inj (Except.ok.inj y)
    rw [num,truth,name,beq_self_eq_true,Bool.true_and,Bool.or_true]
    rfl


end Joint.ModuleSupport.Notice.Use
