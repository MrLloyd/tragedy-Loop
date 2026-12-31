import Protagonist.ModuleUseActor
import Protagonist.ModuleBoardLive

/-! G7 同身份名单以实际当前身份逐一比较，包含全部同面他人，
    允许公告排序与实体遍历顺序不同。 -/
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


open Joint.ModuleSupport.Origin Joint.ModuleSupport.Real Rule.Death
variable {p : Panel} {z later ps : V}

def sameRole (seed : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  let w := exactScope seed g d
  w.current p "模仿犯" (Real.slot g d "模仿犯") == w.current p a (Real.slot g d a)

theorem same_people
    (b : Board seed g d s.now p snap)
    (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s)
    (got : Stamped snap ("模仿犯",1) z later ps)
    (mem : "模仿犯" ∈ g.names) :
    ∃ names : List String, eval active_lib snap active_env same_names =
      .ok (.many .seq Casting.textT (names.map (V.key "文本"))) ∧
      ∀ a, a ∈ names ↔ a ∈ p.living ∧ a ≠ "模仿犯" ∧ sameRole seed g d p a := by
  obtain ⟨xs,read,perm⟩ := b.people init reach (lib:=active_lib) ⟨_,_,rfl,rfl,rfl⟩ active_env
  let others := xs.filter (· != "模仿犯")
  have rest : eval active_lib snap active_env (allExcept Deal.live actor) =
      .ok (.many .seq cardT (others.map (V.key "卡"))) := by
    refine keep_eval (by decide) read ?_ (by intros;rfl)
    intro a _ vs
    let e := ("其余",V.key "卡" a)::("累计." ++ "其余",V.many .seq cardT vs)::active_env
    have who : eval active_lib snap e (v "其余") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
    change eval active_lib snap e _ = _
    rw [neg,no,E.eq,eval_at_un _ (eval_at_bin _ who got.actor)]
    simp only [Binary.apply,Unary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  let selected := others.filter (sameRole seed g d p)
  refine ⟨selected,?_,?_⟩
  · unfold same_names Finale.texts
    apply collect_eval (encode:=V.key "卡") (xs:=selected) (u:=cardT)
    · refine keep_eval (by decide) rest ?_ (by intros;rfl)
      intro a h vs
      let e := ("被复制",V.key "卡" a)::("累计." ++ "被复制",V.many .seq cardT vs)::active_env
      have who : eval active_lib snap e (v "被复制") = .ok (.key "卡" a) := by rw [v,eval.eq_2]; rfl
      have listed_a := (b.sites.listed dec init reach).active (perm.subset (List.mem_filter.mp h).1)
      have owner : Real.host "模仿犯" ∈ g.names := mem
      change eval active_lib snap e _ = _
      rw [E.eq,eval_at_bin _ (b.current listed_a (listed dec init listed_a) who)
        (b.current owner (by decide) got.actor)]
      simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
      apply Bool.eq_iff_iff.mpr
      unfold sameRole
      simp only [beq_iff_eq,V.key.injEq,true_and]
      exact eq_comm
    · intro a _ prev
      rw [Deal.text,eval.eq_4,v,eval.eq_2]
      rfl
  · intro a
    simp [selected,others,perm.mem_iff,and_assoc,and_comm,and_left_comm]

end Joint.ModuleSupport.Notice.Use
