import Rules.FriendlyReview
import Rules.FriendlyProgressAny
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
def item := (v "候选项").second
def ownerExpr := (v "查询").first
def itemEnv := [("候选项",choiceT),("查询",queryT)]
def itemValues (x : Pair) (param : V) (vs : List V) : Row :=
  [("候选项",encoded x),("累计.候选项",.many .seq choiceT vs),("查询",param)]

theorem suffixClosed {σ p lib name d rest}
    (checked : Closed σ p lib) (located : locate name lib = some (d,rest)) :
    Closed σ p rest := by
  induction checked with
  | nil => contradiction
  | add c _ ih =>
    rw [locate] at located
    split at located
    · cases located; exact c
    · exact ih located

def NoAcc : E → Bool
  | .lit _ | .field .. => true
  | .var k => k != "累计.候选项"
  | .un _ a | .call _ a => NoAcc a
  | .bin _ a b | .bind _ a b => NoAcc a && NoAcc b
  | .cond g a b | .fold _ _ g a b => NoAcc g && NoAcc a && NoAcc b
def ExceptAcc (x y : Row) :=
  ∀ k, k ≠ "累计.候选项" → x.lookup k = y.lookup k
theorem ExceptAcc.more {x y} (eq : ExceptAcc x y) (k : String) (a : V) :
    ExceptAcc ((k,a)::x) ((k,a)::y) := by
  intro j different
  simp only [List.lookup_cons,eq j different]

theorem eraseAcc {lib s e env alt} (safe : NoAcc e) (eq : ExceptAcc env alt) :
    eval lib s env e = eval lib s alt e := by
  induction e generalizing env alt with
  | lit v | field _ _ => rw [eval,eval]
  | var k =>
    rw [eval,eval,eq k (by simpa [NoAcc] using safe)]
  | un op x ih | call op x ih =>
    rw [eval,eval,ih safe eq]
  | bin op x y ih jh =>
    simp only [NoAcc,Bool.and_eq_true] at safe
    rw [eval,eval,ih safe.1 eq,jh safe.2 eq]
  | cond g a b ih jh kh =>
    simp only [NoAcc,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih safe.1.1 eq,jh safe.1.2 eq,kh safe.2 eq]
  | bind k x body ih jh =>
    simp only [NoAcc,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih safe.1 eq,jh safe.2 (eq.more k _)]
  | fold name key source start body ih jh kh =>
    simp only [NoAcc,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih safe.1.1 eq,jh safe.1.2 eq,kh safe.2 ((eq.more key _).more name _)]

theorem common {lib lib'} {e : E} {env s}
    (same : ∀ k ∈ e.links, locate k lib = locate k lib') :
    eval lib s env e = eval lib' s env e := by
  induction e generalizing env with
  | lit v | field _ _ | var v => rw [eval,eval]
  | un op x ih => rw [eval,eval,ih same]
  | bin op x y ih jh =>
    simp only [E.links,List.mem_append,or_imp,forall_and] at same
    rw [eval,eval,ih same.1,jh same.2]
  | cond g a b ih jh kh =>
    simp only [E.links,List.mem_append,or_imp,forall_and] at same
    rw [eval,eval]
    simp only [ih same.1.1,jh same.1.2,kh same.2]
  | bind k x body ih jh =>
    simp only [E.links,List.mem_append,or_imp,forall_and] at same
    rw [eval,eval]
    simp only [ih same.1,jh same.2]
  | fold name key source start body ih jh kh =>
    simp only [E.links,List.mem_append,or_imp,forall_and] at same
    rw [eval,eval]
    simp only [ih same.1.1,jh same.1.2,kh same.2]
  | call k x ih =>
    simp only [E.links,List.mem_cons,or_imp,forall_and] at same
    rw [eval,eval,ih same.2]
    apply congrArg
    funext v
    split <;> rename_i eq <;> rw [same.1 _ rfl] at eq <;>
      split <;> rename_i eq' <;> rw [eq] at eq' <;> cases eq' <;> rfl


def effectiveDef := pureDef "G7.有效第六阶段" (seqT optionT) sixEffective
theorem raw_tail : rawLib = effectiveDef :: sixLib := by rfl
theorem same_tree (s : Snapshot) :
    eval rawLib s unitEnv treeMenu = eval sixLib s unitEnv treeMenu := by
  apply common
  have links : treeMenu.links.all (fun k => k != effectiveDef.key) := by decide +kernel
  intro k m
  have hit := List.all_eq_true.mp links k m
  rw [raw_tail,locate,if_neg]
  exact fun h => (bne_iff_ne.mp hit) (eq_of_beq h).symm

theorem same_regular (s : Snapshot) :
    eval rawLib s unitEnv (regular leader) = eval sixLib s unitEnv (regular leader) := by
  apply common
  intro k m
  change k ∈ ["G5.轮值"] at m
  rw [List.mem_singleton] at m
  subst k
  rw [raw_tail,locate,if_neg (by decide)]


theorem skip_defs {key : String} {lib : Library}
    (n : Nat) (h : (lib.take n).all (fun d => d.key != key) = true) :
    locate key lib = locate key (lib.drop n) := by
  induction n generalizing lib with
  | zero => rfl
  | succ n ih =>
    cases lib with
    | nil => rfl
    | cons f fs =>
      simp only [List.take_succ_cons,List.all_cons,Bool.and_eq_true] at h
      rw [locate,if_neg (fun eq => (bne_iff_ne.mp h.1) (eq_of_beq eq))]
      exact ih h.2

theorem same_rows : locate "G7.可声明" rawLib = locate "G7.可声明" menuLib := by
  have drop : rawLib.drop 12 = menuLib := by rfl
  rw [skip_defs (lib := rawLib) 12 (by decide +kernel),drop]

theorem raw_offered {s param out}
    (inp : eval sixLib s unitEnv (regular leader) = .ok param)
    (obs : eval menuLib s [("查询",param)] (offeredRows (v "查询")) = .ok out) :
    eval rawLib s unitEnv (offeredRows (regular leader)) = .ok out := by
  rw [offeredRows,eval.eq_9,same_regular,inp]
  rw [offeredRows,eval.eq_9,v,eval.eq_2,List.lookup_cons] at obs
  change (match h : locate "G7.可声明" rawLib with
    | some (f,tail) => eval tail s [(f.arg,param)] f.body
    | none => .error "悬空或递归引用 G7.可声明") = _
  split <;> rename_i e <;> rw [same_rows] at e <;>
    simp only [beq_self_eq_true,need,Bind.bind,Except.bind] at obs <;>
    split at obs <;> rename_i k <;> rw [e] at k <;> cases k <;> exact obs

theorem actual_inputs :
    infer program.schema 200 sixLib [] "" treeMenu = .ok (seqT optionT) ∧
    infer program.schema 200 sixLib [] "" (regular leader) = .ok queryT ∧
    infer program.schema 200 menuLib [("查询",queryT)] "" (offeredRows (v "查询")) =
      .ok (seqT choiceT) := by
  exact ⟨rfl,rfl,rfl⟩

theorem checks :
    infer program.schema 200 menuLib itemEnv "" (tested ownerExpr) = .ok .bit ∧
    infer program.schema 200 menuLib itemEnv "" (moduleIs "WM") = .ok .bit ∧
    infer program.schema 200 menuLib itemEnv "" Stock.meter = .ok .nat ∧
    infer program.schema 200 menuLib itemEnv "" (conditions false item) = .ok priorT ∧
    infer program.schema 200 menuLib itemEnv "" (historyRows item) = .ok (seqT retryTableT) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem uniform :
    NoAcc (tested ownerExpr) ∧ NoAcc (moduleIs "WM") ∧ NoAcc Stock.meter ∧
    NoAcc (conditions false item) ∧ NoAcc (historyRows item) := by decide +kernel

theorem wizard_checks :
    infer program.schema 219 wizardLib [] "" (moduleIs "WM") = .ok .bit ∧
    infer program.schema 219 wizardLib [] "" Stock.meter = .ok .nat ∧
    infer program.schema 219 wizardLib [] "" (conditions false active) = .ok priorT := by
  exact ⟨rfl,rfl,rfl⟩

end Rule.Friendly.Evidence
