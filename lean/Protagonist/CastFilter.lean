import Protagonist.FactorJoin
import Protagonist.SlotValid
import Protagonist.Initialization

/-! F2 各正式诊断在已给字段上独立取值。缺读或正式调用失败不构成否定。
    原始传输非法与诊断冲突都没有可核实的原始历史。 -/
namespace Joint.CastFilter
open Rule Rule.Casting SlotValid Support

def verdict (s : Snapshot) (key : String) : Bool :=
  match eval rest s [] (expr key) with
  | .ok (.null _) | .error _ => true
  | .ok _ => false

theorem checks_all {s env checks}
    (h : eval rest s env (firstProblem checks) = .ok (.null problemT)) :
    ∀ p ∈ checks, verdict s p.1 = true := by
  induction checks generalizing env with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨t,ht,tail⟩ := SlotValid.step h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · have eq : eval rest s [] (expr q.1) = eval rest s env (expr q.1) := by
        simp [expr,E.b,eval]
      simp [verdict,eq,ht]
    · exact ih tail q m

theorem valid_all {r : Row} (h : Valid r) :
    ∀ p ∈ validators, verdict (view r) p.1 = true := by
  have loc : locate "F2.Valid" library =
      some (⟨"F2.Valid","未定",.opt textT,verdictT,firstProblem validators⟩,rest) := rfl
  obtain ⟨_,_,_,he,_⟩ := (root loc).mp h.2
  exact checks_all (env := [("未定",.null textT)]) he

def sent : Support.Axis := ("0",["1"])

def guards (tests : List (String × Bool)) : List Factor :=
  tests.map fun (name,b) => Factor.guard name sent.1 b

def allow (tests : List (String × Bool)) :=
  (Network.run (Network.build 0 (Network.seed [sent]) (guards tests))).domain.contains ("0","1")

theorem allow_iff (tests : List (String × Bool)) :
    allow tests = true ↔ ∀ p ∈ tests, p.2 = true := by
  let v : Domain := [("0","1")]
  let b := Network.seed [sent]
  let fs := guards tests
  rw [allow,List.contains_iff]
  constructor
  · intro kept p mem
    let f := Factor.guard p.1 sent.1 p.2
    have hf : f ∈ fs := List.mem_map.mpr ⟨p,mem,rfl⟩
    obtain ⟨row,hr,_,_⟩ := Network.stable 0 b fs f hf ("0","1") kept (by simp [f,Factor.table,
      BuildScan.full,Factor.plan,Factor.guard,sent])
    exact ((f.row_iff row).mp hr).2
  · intro all
    have one : Network.Single v := by simp [v,Network.Single]
    have ok : Network.Satisfies v fs := by
      intro f hf
      obtain ⟨⟨k,test⟩,hm,rfl⟩ := List.mem_map.mp hf
      refine ⟨v,?_,List.Subset.refl _⟩
      rw [Factor.row_iff]
      exact ⟨by simp [v,Factor.guard,Box,atoms,sent],all _ hm⟩
    have small : v ⊆ b.domain := List.Subset.refl _
    exact (Network.survives one ok 0 b).mpr small List.mem_cons_self

def tests (s : Snapshot) := validators.map fun p => (p.1,verdict s p.1)

theorem allow_valid {r : Row} (h : Valid r) : allow (tests (view r)) = true := by
  apply (allow_iff _).mpr
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact valid_all h p hp

def invalidParsed : Init.Parsed → Bool
  | .ok (_, .ok r) => !allow (tests (view r))
  | _ => true

def invalid (w : String) : Bool :=
  invalidParsed (Init.readFields (Lean.Json.parse w))

/-- 原解析及解码错误仍写入初始化树。单独的提前拒绝只来自成功解码后的 F2。 -/
def conflict : Init.Parsed → Bool
  | .ok (j, .ok r) => invalidParsed (.ok (j, .ok r))
  | _ => false

theorem conflict_invalid (raw : Init.Parsed) (h : conflict raw = true) :
    invalidParsed raw = true := by
  cases raw with
  | error => contradiction
  | ok pair =>
    obtain ⟨j,x⟩ := pair
    cases x
    · contradiction
    · exact h

theorem invalid_empty (q : Query) (w : String) (h : invalid w = true) :
    ∀ j, Lean.Json.parse w = .ok j → begin? q j = .ok none := by
  intro j hj
  cases e : parse j with
  | error => simp [begin?,e,Except.isOk]; rfl
  | ok r =>
    obtain ⟨d,v⟩ := (legal_iff j r).mp e
    simp [invalid,invalidParsed,Init.readFields,Except.map,hj,d,allow_valid v] at h

end Joint.CastFilter
