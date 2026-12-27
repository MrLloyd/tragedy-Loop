import HistoryRules.Delta
import Space.SafetyFrame

/-! A1。整步比较会包含发布读取的隐藏字段。此处单独检查主写表达式，
    通过只读当前视图的闭包后，只比对该式的传递依赖及局部环境。 -/
namespace HistoryRules
open Rule Rule.Machine Rule.Space.Safety

namespace MemoRead

private def names := Round.program.schema.map Field.name

private def nowRoots (lib : Library) : List String :=
  lib.foldr (fun d roots =>
    if readsWithin names roots d.body then d.key :: roots else roots) []

/-- 静态候选仍须整库复核。重名或不满足闭包的情况安全回退。 -/
private def checked : Option {roots : List String //
    sealedReads Round.program.library names roots = true} :=
  let roots := nowRoots Round.program.library
  if h : sealedReads Round.program.library names roots then some ⟨roots,h⟩ else none

private def admits (lib : Library) (fs : List String)
    (opt : Option {roots : List String // sealedReads lib fs roots = true}) (e : E) : Bool :=
  match opt with
  | some roots => readsWithin fs roots.val e
  | none => false

private def allowed (e : E) := admits Round.program.library names checked e

private def nowOnly (s : Snapshot) : Snapshot := ⟨s.now,[],[],[]⟩

private theorem stripOf (lib : Library) (fs : List String)
    (opt : Option {roots : List String // sealedReads lib fs roots = true})
    (s : Snapshot) (env : Row) (e : E)
    (h : admits lib fs opt e = true) :
    eval lib s env e = eval lib (nowOnly s) env e := by
  cases opt with
  | none => contradiction
  | some roots =>
    exact frame_eval (s := s) (t := nowOnly s) (fun _ _ => rfl) lib roots.property e env h

private theorem strip (s : Snapshot) (env : Row) (e : E) (h : allowed e = true) :
    eval Round.program.library s env e = eval Round.program.library (nowOnly s) env e :=
  stripOf _ names checked s env e h

private def ruleIndex := Frame.index Round.program.library
private def footprint (e : E) := compact (Frame.deps ruleIndex e)
private def input (s : Snapshot) (ks : Fields) := ks.map (fun k => s.now.lookup k)

private theorem same {s t : Snapshot} {e : E} (env : Row) (h : allowed e = true)
    (eq : input s (footprint e) = input t (footprint e)) :
    eval Round.program.library s env e = eval Round.program.library t env e := by
  rw [strip s env e h,strip t env e h]
  apply Frame.eval_eq
  intro w k m
  have now : s.now.lookup k = t.now.lookup k := List.map_eq_map_iff.mp eq k (mem_compact.mpr m)
  cases w <;> simp only [readAt,nowOnly,now]

structure Saved where
  field : String
  expr : E
  env : Row
  ks : Fields
  values : List (Option V)
  answer : Result V
  valid : ∀ t : Snapshot, input t ks = values → answer = eval Round.program.library t env expr

def remember (field : String) (s : Snapshot) (env : Row) (e : E) (xs : List Saved) :
    Result V × List Saved :=
  let v := eval Round.program.library s env e
  if h : allowed e then
    let ks := footprint e
    let row : Saved := ⟨field,e,env,ks,input s ks,v,fun _ eq => same env h eq.symm⟩
    (v,row :: xs.take 95)
  else (v,xs)

theorem remember_eq (field : String) (s : Snapshot) (env : Row) (e : E) (xs : List Saved) :
    (remember field s env e xs).1 = eval Round.program.library s env e := by
  simp only [remember]; split <;> rfl

def matchesInput (field : String) (s : Snapshot) (env : Row) (e : E) (row : Saved) : Bool :=
  field == row.field && decide (env = row.env) && decide (e = row.expr) &&
    decide (input s row.ks = row.values)

theorem matches_eq {field s env e row} (hit : matchesInput field s env e row = true) :
    row.answer = eval Round.program.library s env e := by
  simp only [matchesInput,Bool.and_eq_true,decide_eq_true_eq] at hit
  rw [hit.1.1.2,hit.1.2]
  exact row.valid s hit.2

end MemoRead

structure Memo where
  private entries : List MemoRead.Saved
  deltas : List Delta.Saved

def emptyMemo : Memo := ⟨[],[]⟩

namespace MemoRead

abbrev Run (α : Type) := Result α × Memo × Nat

private def saved (r : Result V × List Saved) (ds : List Delta.Saved) : Run V :=
  (r.1,⟨r.2,ds⟩,0)

private theorem saved_eq (r : Result V × List Saved) (ds : List Delta.Saved) : (saved r ds).1 = r.1 := rfl

/-- 字段名只影响尝试顺序。复用依据是整式、环境和读值相等。 -/
def get (field : String) (s : Snapshot) (env : Row) (e : E) (cache : Memo) : Run V :=
  match cache.entries.find? (matchesInput field s env e) with
  | some row => (row.answer,cache,1)
  | none => saved (remember field s env e cache.entries) cache.deltas

theorem get_eq (field : String) (s : Snapshot) (env : Row) (e : E) (cache : Memo) :
    (get field s env e cache).1 = eval Round.program.library s env e := by
  unfold get
  split
  · rename_i row h
    exact matches_eq (field := field) (s := s) (env := env) (e := e) (row := row)
      (List.find?_some h)
  · rw [saved_eq,remember_eq]

end MemoRead
end HistoryRules
