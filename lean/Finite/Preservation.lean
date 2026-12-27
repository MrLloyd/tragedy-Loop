import Finite.Eval
import Finite.Termination

namespace Rule.Retry

/-- 在有序原始域上比较整个有效域，连同标签、响应和关联输出。
    额外重复、删选项、乱序或换载荷都不能通过。 -/
def auditDomain [DecidableEq α] (c : Context) (h : List Record)
    (raw candidate : List (Offer α)) := decide (candidate = effective c h raw)

theorem audit_exact [DecidableEq α] (c : Context) (h : List Record)
    (raw candidate : List (Offer α)) (ha : auditDomain c h raw candidate)
    (x : Offer α) : x ∈ candidate ↔ x ∈ raw ∧ ¬excluded c h x.intent := by
  have he := of_decide_eq_true ha
  rw [he]
  exact exact_domain _ _ _ _

theorem detects_drop [DecidableEq α] (c : Context) (h : List Record)
    (raw candidate : List (Offer α)) (x : Offer α)
    (hr : x ∈ raw) (he : ¬excluded c h x.intent) (hm : x ∉ candidate) :
    auditDomain c h raw candidate = false := by
  cases hf : auditDomain c h raw candidate with
  | false => rfl
  | true => exact False.elim (hm ((audit_exact c h raw candidate hf x).mpr ⟨hr,he⟩))

end Rule.Retry

namespace Rule.Retention

/-! 本版采用全保留策略。没有裁定外的归约规则。下列证书只接受完整状态相同
    （含日志、次数、待办）的端点；不以末盘相同断定等价。 -/
variable {S L O A W : Type}

def certificate [DecidableEq S] (original candidate : S) : Bool :=
  decide (original = candidate)

/-- A 包含模式、决策者、商议者、整域及抽取支持，O 含消息及受众。
    关系两向保持每个标签、每条消息以及对应的实际后继。 -/
def Matches (edge : S → L → O → S → Prop)
    (menu : S → A) (view : S → Fin 4 → List O) (winner : S → Option W)
    (related : S → S → Prop) : Prop :=
  ∀ a b, related a b →
    menu a = menu b ∧ (∀ i, view a i = view b i) ∧ winner a = winner b ∧
    (∀ l o x, edge a l o x → ∃ y, edge b l o y ∧ related x y) ∧
    (∀ l o y, edge b l o y → ∃ x, edge a l o x ∧ related x y)

theorem certificate_matches [DecidableEq S] (edge : S → L → O → S → Prop)
    (menu : S → A) (view : S → Fin 4 → List O) (winner : S → Option W) :
    Matches edge menu view winner (fun a b => certificate a b) := by
  intro a b hab
  have eq := of_decide_eq_true hab
  subst b
  exact ⟨rfl, fun _ => rfl, rfl,
    fun _ _ x h => ⟨x,h,by simp [certificate]⟩,
    fun _ _ y h => ⟨y,h,by simp [certificate]⟩⟩

inductive Follow (edge : S → L → O → S → Prop) : S → List (L × O) → S → Prop
  | stop (a : S) : Follow edge a [] a
  | step {a b c : S} {l : L} {o : O} {tail : List (L × O)} :
    edge a l o b → Follow edge b tail c → Follow edge a ((l,o) :: tail) c

theorem all_futures [DecidableEq S] (edge : S → L → O → S → Prop)
    {a b : S} (h : certificate a b) (trace : List (L × O)) (z : S) :
    Follow edge a trace z ↔ Follow edge b trace z := by
  rw [of_decide_eq_true h]

/-- 审查候选替换还要求两边都是实际路径，并严格缩短。生产策略不提出任何替换。 -/
def Shorter [DecidableEq S] (edge : S → L → O → S → Prop) (a : S)
    (new old : List (L × O)) : Prop :=
  new.length < old.length ∧ ∃ x y, Follow edge a old x ∧ Follow edge a new y ∧ certificate x y

theorem shrinking_terminates [DecidableEq S] (edge : S → L → O → S → Prop) (a : S)
    (xs : Nat → List (L × O)) (rewrite : ∀ n, Shorter edge a (xs (n+1)) (xs n)) : False :=
  Lifetime.no_chain (fun n => (xs n).length) fun n => (rewrite n).1

end Rule.Retention
