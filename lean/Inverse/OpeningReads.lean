import Inverse.OpeningQuery
import Inverse.HermitCasting
import Space.SafetyFrame

/-! 首盘中仙人限度与标题均不在开局表达式的读集内。
    只登记首轮复原及以前的项，不涉及之后的事件或友好能力。 -/
namespace Inverse.OpeningReads
open Rule Rule.Machine Rule.Space.Safety

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

private def offerTerms : Offer → List E
  | .auto => []
  | .select g xs => [g,xs]
  | .draw xs => [xs]
  | .matchRows g w l r => [g,w,l,r]
  | .words g w xs => [g,w,xs]

private def exitTerms : Exit → List E
  | .ret e | .endGame e => [e]
  | _ => []

def nodeTerms (n : Node) : List E :=
  [n.guard,n.talk,n.effect.messages] ++ offerTerms n.offer ++
    (n.effect.pre ++ n.effect.patch).map Prod.snd ++
    n.effect.exits.flatMap (fun e => e.1 :: exitTerms e.2)

/-- 取装配后的正式节点，含复原边在 Round.program 追加的 reset。 -/
def openingNodes := Round.program.nodes.take Flow.start.length

def terms : List E :=
  Round.program.publish :: (Deal.initialWrites.map (fun w => Casting.expr w.root)) ++
    openingNodes.flatMap nodeTerms

private def keys :=
  (History.library ++ Finale.drawLibrary ++ Deal.giveRoots ++ Deal.restoreRoots ++
    Casting.assignment ++ Casting.catalog).map Formula.key

private def fields :=
  let names := (Casting.layout.map Prod.fst ++ Flow.seed.map Prod.fst).filter
    (fun k => k != "extra.limit" && k != "title")
  names.map (View.now,·) ++ names.map (View.frozen,·)


private theorem sealed : sealedViews Round.program.library fields keys = true := by
  decide +kernel

private theorem checked : terms.all (watched fields keys) = true := by
  decide +kernel

private theorem noLimit :
    fields.all (fun f => f.2 != "extra.limit" && f.2 != "title") = true := by decide +kernel

/-- 逐项对应实际控制、输入域、效果、消息、公开差分和初始化表达式。
    其余读取相同时，任意替换限度或标题都不影响这些求值。 -/
theorem eval_eq {s t : Snapshot}
    (same : ∀ w k, k ≠ "extra.limit" → k ≠ "title" → readAt s w k = readAt t w k)
    {e : E} (m : e ∈ terms) (env : Row) :
    eval Round.program.library s env e = eval Round.program.library t env e := by
  apply views_equal _ _ sealed _ _ (List.all_eq_true.mp checked e m)
  intro w k mem
  have both := List.all_eq_true.mp noLimit _ mem
  simp only [Bool.and_eq_true,bne_iff_ne] at both
  exact same w k both.1 both.2

theorem node_eval_eq {s t : Snapshot}
    (same : ∀ w k, k ≠ "extra.limit" → k ≠ "title" → readAt s w k = readAt t w k)
    {node : Node} (hn : node ∈ openingNodes) {e : E} (he : e ∈ nodeTerms node) (env : Row) :
    eval Round.program.library s env e = eval Round.program.library t env e :=
  eval_eq same (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨node,hn,he⟩))) env

end Inverse.OpeningReads

namespace Inverse.HermitCasting
open Rule

/-- 在首盘选用任何具体检验值，整行投影后的族键不变。 -/
theorem retune_key (y : Nat) (r : Row) :
    Opening.familyKey (retune y r) = Opening.familyKey r := by
  unfold Opening.familyKey
  congr 1
  rw [retune,List.map_map,List.map_inj_left]
  rintro ⟨k,v⟩ _
  simp only [Function.comp_apply,changeValue]
  split
  · subst k
    split <;> rfl
  · rfl

def retuneSnapshot (y : Nat) (s : Snapshot) : Snapshot :=
  {s with now := retune y s.now, frozen := retune y s.frozen}

theorem retune_eval (y : Nat) (s : Snapshot) {e : E} (he : e ∈ OpeningReads.terms)
    (env : Row) :
    eval Round.program.library (retuneSnapshot y s) env e =
      eval Round.program.library s env e := by
  apply OpeningReads.eval_eq _ he
  intro w k hk _
  cases w <;> simp only [readAt,retuneSnapshot,retune_other y _ _ hk]

end Inverse.HermitCasting
