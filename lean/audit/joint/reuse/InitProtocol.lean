import Protagonist.Protocol
import Protagonist.Projection

/-! 制作族及初始化复用的独立验收。只在证明中擦除计划内共享值，不提供运行入口。
    同一协议请求的回复和下一个会话投影不依赖是否保留旧制作族及初始化表。 -/
namespace Audit.InitProtocol
open Joint Lean

def clear (s : Session) := s.forget.strip

def erase (m : Memory) : Memory := m.map clear
def project (r : Reply) : Reply := (erase r.1, r.2)

theorem reject_eq (old : Memory) (status why : String) :
    project (reject (erase old) status why) = project (reject old status why) := by
  cases old <;> rfl

theorem versioned_eq (old : Memory) (j : Json) :
    versioned (erase old) j = (versioned old j).map clear := by
  cases old with
  | none => rfl
  | some s =>
    simp only [versioned, erase, Option.map, Bind.bind, Except.bind]
    cases h : j.getObjValAs? Nat "version" with
    | error => rfl
    | ok v =>
      by_cases eq : (v == s.version) = true <;>
        simp only [clear, Session.forget, Session.strip, eq, if_true, if_false] <;> rfl

theorem commit_eq (old : Memory) (res : Except String (Session × Json)) :
    project (commit (erase old) res) = project (commit old res) := by
  cases res with
  | ok => rfl
  | error => exact reject_eq ..

theorem strip_run_eq (s : Session) (n : Nat) :
    ((s.strip).run n).map (fun (t,j) => (t.strip,j)) =
    (s.run n).map (fun (t,j) => (t.strip,j)) := by
  rw [Session.run_strip, Session.run_strip]
  rfl

theorem project_strip (old : Memory) (res : Except String (Session × Json)) :
    project (commit old (res.map (fun (t,j) => (t.strip,j)))) = project (commit old res) := by
  cases res <;> rfl

theorem more_eq (old : Memory) (s : Session) (n : Nat) :
    project (commit (erase old) ((clear s).run n)) = project (commit old (s.run n)) := by
  rw [commit_eq, ← project_strip]
  unfold clear
  rw [strip_run_eq, project_strip, Session.run_forget]
  cases s.run n <;> rfl

theorem finish_eq (old : Memory) (res : Except String (Session × Json)) :
    erase (commit (erase old) res).1 = erase (commit old res).1 ∧
    (commit (erase old) res).2 = (commit old res).2 := by
  have h := commit_eq old res
  exact Prod.mk.inj h

theorem ver_eq (old : Memory) : (erase old).map (·.version) = old.map (·.version) := by
  cases old <;> rfl

/-- 将协议实际 do 分支的投影等式降到成功续行。 -/
theorem viaBind {α : Type} (x : Except String α) (f g : α → Except String Reply)
    (h : ∀ a, (f a).map project = (g a).map project) :
    (x >>= f).map project = (x >>= g).map project := by
  cases x with
  | error => rfl
  | ok a => exact h a

theorem viaVersion (x : Except String Session) (f g : Session → Except String Reply)
    (h : ∀ a, (f (clear a)).map project = (g a).map project) :
    (x.map clear >>= f).map project = (x >>= g).map project := by
  cases x with
  | error => rfl
  | ok a => exact h a

theorem viaBase (x : Except String Session) (f g : Memory → Except String Reply)
    (h : ∀ a, (f (some (clear a))).map project = (g (some a)).map project) :
    ((some <$> x.map clear) >>= f).map project =
    ((some <$> x) >>= g).map project := by
  cases x with
  | error => rfl
  | ok a => exact h a

theorem viaIf (p : Prop) [Decidable p] (a b c d : Except String Reply)
    (yes : a.map project = c.map project) (no : b.map project = d.map project) :
    (if p then a else b).map project = (if p then c else d).map project := by
  split <;> assumption

theorem idem (old : Memory) : erase (erase old) = erase old := by cases old <;> rfl

theorem viaPure {α : Type} (x : α) (f g : α → Except String Reply)
    (h : (f x).map project = (g x).map project) :
    (pure x >>= f).map project = (pure x >>= g).map project := h

theorem viaIntake (j : Json) (f g : Intake → Except String Reply)
    (h : ∀ a, (f a).map project = (g a).map project) :
    (intake j >>= f).map project = (intake j >>= g).map project := viaBind _ f g h

theorem viaThrow {α : Type} (e : String) (f g : α → Except String Reply) :
    (throw e >>= f).map project = (throw e >>= g).map project := rfl

set_option maxHeartbeats 650000 in
theorem handle_eq (old : Memory) (j : Json) :
    (handle (erase old) j).map project = (handle old j).map project := by
  -- 验证全部分支。错误不执行其后的续行；没有分别抄写两份请求实现。
  dsimp only [handle]
  apply viaBind; intro op
  apply viaBind; intro work
  apply viaIf
  case no => rfl
  apply viaPure
  apply viaIf
  -- more 从已有会话续行，实际使用 run_strip 和 run_forget。
  case yes =>
    apply viaBind; intro
    rw [versioned_eq]
    apply viaVersion; intro s
    exact congrArg Except.ok (more_eq old s work)
  apply viaPure
  apply viaIf
  case no => rfl
  apply viaPure
  apply viaBind; intro
  apply viaIf
  -- 其余路径分别核对 mode、追加版本、显式席号、intake 和提交。
  all_goals first | apply viaPure | (apply viaBind; intro mode)
  all_goals apply viaIf
  all_goals first | apply viaThrow | apply viaPure
  all_goals apply viaIf
  all_goals first | apply viaPure | (rw [versioned_eq]; apply viaBase; intro s)
  all_goals apply viaBind; intro aud
  all_goals apply viaIf
  all_goals first | apply viaPure | (apply viaBind; intro vs; apply viaIf)
  all_goals first | apply viaThrow | apply viaPure | skip
  all_goals apply viaIntake; intro parsed; cases parsed <;> simp only
  all_goals first | apply viaIf | exact congrArg Except.ok (reject_eq ..) | skip
  all_goals first | apply viaThrow | apply viaPure | skip
  all_goals try apply viaIf
  all_goals try apply viaPure
  all_goals try apply viaIf
  all_goals try apply viaPure
  all_goals
    simp only [ver_eq, pure, Except.pure, Except.map, project, (finish_eq old _).1, (finish_eq old _).2, idem]
    <;> rfl

theorem request_eq (old : Memory) (line : String) :
    project (request (erase old) line) = project (request old line) := by
  unfold request
  cases Json.parse line with
  | error => exact reject_eq ..
  | ok j =>
    have h := handle_eq old j
    simp only [Bind.bind, Except.bind]
    cases a : handle (erase old) j <;> cases b : handle old j <;>
      simp only [a,b,Except.map] at h
    · exact reject_eq ..
    · contradiction
    · contradiction
    · exact Except.ok.inj h

/-- 单步保持投影关系和实发字符串，可沿任意有限输入列归纳。 -/
theorem request_congr {m n : Memory} (h : erase m = erase n) (line : String) :
    erase (request m line).1 = erase (request n line).1 ∧
    (request m line).2.compress = (request n line).2.compress := by
  have eq := (request_eq m line).symm.trans
    ((congrArg (fun x => project (request x line)) h).trans (request_eq n line))
  have pair := Prod.mk.inj eq
  exact ⟨pair.1, congrArg Json.compress pair.2⟩

theorem start_projection (q : Query) (v : Nat) (prior : List Hit) :
    (Session.start q v prior).map clear =
      (makePlan q).map (fun p => ({version := v, plan := p, initial := p.family 0, prior := prior} : Session)) := by
  unfold Session.start
  cases makePlan q <;> rfl

theorem coverage (s : Session) : (clear s).Covered ↔ s.Covered :=
  ⟨fun h => ⟨h.ready, h.sound, h.prior, h.past⟩,fun h => ⟨h.ready, h.sound, h.prior, h.past⟩⟩

#print axioms more_eq
#print axioms start_projection
#print axioms coverage
#print axioms handle_eq
#print axioms request_eq
#print axioms request_congr
end Audit.InitProtocol
