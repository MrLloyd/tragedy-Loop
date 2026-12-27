import Calculus.Eval
import Calculus.Check
namespace Rule.Space.Safety

/-- 有限闭包只用于证明。按视图与字段对逐项登记，历史、冻结与当前读取互不替代。 -/
def watched (fields : List (View × String)) (keys : List String) : E → Bool
  | .lit _ | .var _ => true
  | .field w k => fields.contains (w,k)
  | .un _ a => watched fields keys a
  | .call k x => keys.contains k && watched fields keys x
  | .bin _ a b | .bind _ a b => watched fields keys a && watched fields keys b
  | .cond a b c | .fold _ _ a b c =>
    watched fields keys a && watched fields keys b && watched fields keys c

def sealedViews (lib : Library) (fields : List (View × String)) (keys : List String) :=
  lib.all fun d => !keys.contains d.key || watched fields keys d.body

def SameRead (s t : Snapshot) (fields : List (View × String)) :=
  ∀ w k, (w,k) ∈ fields → readAt s w k = readAt t w k

private theorem located_row {lib k d rest} (found : locate k lib = some (d,rest)) :
    d ∈ lib ∧ d.key = k ∧ rest ⊆ lib := by
  induction lib with
  | nil => contradiction
  | cons a xs ih =>
    rw [locate] at found
    split at found
    · rename_i eq
      cases found
      exact ⟨List.mem_cons_self ..,beq_iff_eq.mp eq,fun _ h => List.mem_cons_of_mem _ h⟩
    · obtain ⟨m,e,r⟩ := ih found
      exact ⟨List.mem_cons_of_mem _ m,e,fun _ h => List.mem_cons_of_mem _ (r h)⟩

private theorem frame_aux {lib fields keys s t} (fixed : SameRead s t fields)
    (linked : ∀ k ∈ keys, ∀ d rest, locate k lib = some (d,rest) →
      ∀ env, eval rest s env d.body = eval rest t env d.body)
    (e : E) (env : Row) (ok : watched fields keys e = true) :
    eval lib s env e = eval lib t env e := by
  induction e generalizing env with
  | lit x | var x => simp only [eval]
  | field w k =>
    simp only [eval.eq_3,fixed w k (List.contains_iff_mem.mp ok)]
  | un op x ih => rw [eval.eq_4,eval.eq_4,ih _ ok]
  | bin op x y ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval.eq_5,eval.eq_5,ix _ a,iy _ b]
  | cond x y z ix iy iz =>
    simp only [watched,Bool.and_eq_true] at ok
    rw [eval.eq_6,eval.eq_6,ix _ ok.1.1,iy _ ok.1.2,iz _ ok.2]
  | bind n x y ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [eval.eq_7,ix _ a,fun env => iy env b]
  | fold i j x y z ix iy iz =>
    simp only [watched,Bool.and_eq_true] at ok
    simp only [eval.eq_8,ix _ ok.1.1,iy _ ok.1.2,fun env => iz env ok.2]
  | call k x ih =>
    obtain ⟨present,sub⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval.eq_9,eval.eq_9,ih _ sub]
    cases hit : locate k lib with
    | none => rfl
    | some e =>
      obtain ⟨d,ds⟩ := e
      simp only [linked k (List.contains_iff_mem.mp present) _ _ hit]

theorem views_equal {fields keys s t} (fixed : SameRead s t fields)
    (lib : Library) (closed : sealedViews lib fields keys = true)
    (e : E) (env : Row) (ok : watched fields keys e = true) :
    eval lib s env e = eval lib t env e := by
  apply frame_aux fixed _ e env ok
  intro k known d rest hit locals
  obtain ⟨mem,name,sub⟩ := located_row hit
  have bound := List.all_eq_true.mp closed _ mem
  have inside : watched fields keys d.body = true := by
    simpa [name,known] using bound
  have next : sealedViews rest fields keys = true :=
    List.all_eq_true.mpr fun r m => List.all_eq_true.mp closed _ (sub m)
  exact views_equal fixed rest next _ locals inside
termination_by lib.length
decreasing_by exact locate_lt hit

/-- 只读当前值的特例。冻结及历史读取均不在列表中。 -/
def readsWithin (fields keys : List String) := watched (fields.map (View.now, ·)) keys
def sealedReads (lib : Library) (fields keys : List String) :=
  sealedViews lib (fields.map (View.now, ·)) keys

def EqualOn (s t : Snapshot) (fields : List String) :=
  ∀ k ∈ fields, s.now.lookup k = t.now.lookup k

theorem frame_eval {fields keys s t} (fixed : EqualOn s t fields)
    (lib : Library) (closed : sealedReads lib fields keys = true)
    (e : E) (env : Row) (ok : readsWithin fields keys e = true) :
    eval lib s env e = eval lib t env e := by
  apply views_equal _ _ closed _ _ ok
  intro w k m
  obtain ⟨_,member,eq⟩ := List.mem_map.mp m
  cases eq
  simp only [readAt,fixed _ member]

end Rule.Space.Safety
