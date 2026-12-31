import Protagonist.ModuleEndLiterals
import Protagonist.ModuleBoardTotals

/-! 全部副线的轮末判定。低人数与不安总和按同一 80 读点计算，
    无权读取其他轮的生者或牌堆，不相关副线由正式 F1 目录排除。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

theorem live_80 : Ledger.LiveLink judgements := ⟨_,_,rfl,rfl,rfl⟩

theorem hit_bool {k : String} {x : E} {u : State} {b : Bool}
    (test : testsFor k = [x]) (read : eval judgements (view 80 u) (keyed k) x = .ok (.b b)) :
    RuleHit u k ↔ b = true := by rw [hit_one test,read];simp

theorem nat_eval {lib snap env} (n : Nat) :
    eval lib snap env (E.n n) = .ok (.n n) := by rw [E.n,eval.eq_1];rfl

theorem size_eval {lib snap env x} {xs ys : List String}
    (read : eval lib snap env x = .ok (.many .seq cardT (xs.map (V.key "卡"))))
    (perm : xs.Perm ys) :
    eval lib snap env x.size = .ok (.n ys.length) := by
  rw [E.size,Death.eval_at_un _ read,← perm.length_eq,← List.length_map (f:=V.key "卡") (as:=xs)]
  rfl

theorem AtEnd.mz8 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "MZ.R8" ↔ e.start.post.living.length ≤ 6 := by
  obtain ⟨xs,read,perm⟩ := (h.board dec init).people init h.reach live_80 (keyed "MZ.R8")
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le live.size (.n 6)) (by rw [literals];rfl)
    (Death.eval_at_bin .le (size_eval read perm) (nat_eval 6))

theorem AtEnd.mc10 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "MC.R10" ↔ 12 ≤ (e.start.post.living.map e.start.post.uneasy).sum := by
  have b := h.board dec init
  obtain ⟨xs,read,perm⟩ := b.people init h.reach live_80 (keyed "MC.R10")
  have total := summed (name:="条件卡") (e:=Stock.uneasy (v "条件卡"))
    (by decide) read perm e.start.post.uneasy (by
      intro x mem n
      have present := (b.sites.listed dec init h.reach).active mem
      exact b.uneasy (listed dec init present) (by decide) (by rw [v,eval.eq_2];rfl))
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le (.n 12) (Round.sumOf "条件卡" live (Stock.uneasy (v "条件卡"))))
    (by rw [literals];rfl) (enough total 12)

def sideLoss (g : Input) (b : Panel) :=
  (g.p.x.contains "MZ.R8" && b.living.length ≤ 6) ||
    (g.p.x.contains "MC.R10" && 12 ≤ (b.living.map b.uneasy).sum)

theorem AtEnd.sides (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    (∃ k ∈ g.p.x, RuleHit u k) ↔ sideLoss g e.start.post = true := by
  simp only [sideLoss,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨k,mem,hit⟩
    by_cases mz : k = "MZ.R8"
    · subst k;exact Or.inl ⟨mem,(h.mz8 dec init).mp hit⟩
    by_cases mc : k = "MC.R10"
    · subst k;exact Or.inr ⟨mem,(h.mc10 dec init).mp hit⟩
    exact False.elim (hit_none (side_range ((sides_actual dec init).other k mem).listed mz mc) _ hit)
  · rintro (⟨m,b⟩|⟨m,b⟩)
    · exact ⟨_,m,(h.mz8 dec init).mpr b⟩
    · exact ⟨_,m,(h.mc10 dec init).mpr b⟩

theorem AtEnd.at_main (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    ∃ y, ActiveY u y ∧
      (hasCause u env ↔ sideLoss g e.start.post = true ∨ RuleHit u y ∨
        Selected (anyGone (exactScope r g d) e.start.post)) := by
  obtain ⟨y,picked,hit⟩ := h.causes dec init
  refine ⟨y,picked,?_⟩
  rw [hit,← h.sides dec init]
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
  rw [@or_comm (RuleHit u y),or_assoc]

end Joint.ModuleSupport.Delta
