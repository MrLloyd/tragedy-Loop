import Finite.Death
import Calculus.Collections

/-! 从实位与虚位的任意序列到 G10 阈值。结论保留整个袋及来源号。 -/
namespace Rule.Death
open Neighborhood

set_option maxRecDepth 4096

theorem eval_at_call {lib s env k e v f ds}
    (arg : eval lib s env e = .ok v) (address : locate k lib = some (f,ds)) :
    eval lib s env (.call k e) = eval ds s [(f.arg,v)] f.body := by
  rw [eval,arg,address]
  rfl

theorem eval_at_bin {lib s env x y a b} (op : Binary)
    (hx : eval lib s env x = .ok a) (hy : eval lib s env y = .ok b) :
    eval lib s env (.bin op x y) = op.apply a b := by
  rw [eval,hx,hy]
  rfl

theorem eval_at_un {lib s env x a} (op : Unary)
    (hx : eval lib s env x = .ok a) :
    eval lib s env (.un op x) = op.apply a := by
  rw [eval,hx]
  rfl

def cardV (a : String) := V.key "卡" a
def areaV (z : String) := V.key "区域" z
abbrev Coord := String × String
def coord (r : Coord) := V.pair (cardV r.1) (areaV r.2)
def coords (xs : List Coord) := V.many .seq (.pair card area) (xs.map coord)

def selectPos (a : String) (here : String) (r : Coord) :=
  if r.1 == a then r.2 else here

def effectivePos (ov : List Coord) (r : Coord) :=
  ov.foldl (selectPos r.1) r.2

theorem key_test (t x y : String) :
    (V.key t x == V.key t y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem override_step (lib : Library) (s : Snapshot) (r c : Coord) (q : V) (z : String) :
    eval lib s [("覆盖",coord c),("区域",areaV z),("位置",.pair (coord r) q)] overrideBody =
      .ok (areaV (selectPos r.1 z c)) := by
  have h : eval lib s [("覆盖",coord c),("区域",areaV z),("位置",.pair (coord r) q)]
      (.eq (.first (.var "覆盖")) (.first (.first (.var "位置")))) =
      .ok (.b (c.1 == r.1)) := by
    simp only [E.eq,E.first,eval]
    rw [← key_test "卡"]
    rfl
  unfold overrideBody
  rw [eval_cond h]
  unfold selectPos
  cases (c.1 == r.1) <;> simp only [E.second,eval] <;> rfl

private theorem override_rows (lib : Library) (s : Snapshot) (r : Coord)
    (q : V) (xs : List Coord) (z : String) :
    (xs.map coord).foldlM (fun a x => eval lib s
      [("覆盖",x),("区域",a),("位置",.pair (coord r) q)] overrideBody) (areaV z) =
      .ok (areaV (xs.foldl (selectPos r.1) z)) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldlM_cons,List.foldl_cons,override_step]
    exact ih _

theorem location_exact (lib : Library) (s : Snapshot) (r : Coord) (ov : List Coord) :
    eval lib s [("位置",.pair (coord r) (coords ov))] location.body =
      .ok (areaV (effectivePos ov r)) := by
  simp only [location,E.first,E.second,eval]
  exact override_rows lib s r (coords ov) ov r.2

def actorReq (i : Nat) (c : Coord) := V.pair (.n i) (.just (cardV c.1))
def heroReq (i : Nat) := V.pair (.n i) (.null card)
def requestSeq (xs : List V) := V.many .seq requestTy xs
def inZone (z : String) (i : Nat) (xs ov : List Coord) :=
  V.pair (areaV z) (.pair (.n i) (.pair (coords xs) (coords ov)))
def selectReq (z : String) (i : Nat) (ov : List Coord) (acc : List V) (r : Coord) :=
  if effectivePos ov r == z then acc ++ [actorReq i r] else acc

private theorem gather_step (lib ds : Library) (s : Snapshot) (z : String) (i : Nat)
    (xs ov : List Coord) (r : Coord) (acc : List V)
    (hl : locate location.key lib = some (location,ds)) :
    eval lib s [("活卡",coord r),("请求",requestSeq acc),("目标",inZone z i xs ov)] gatherBody =
      .ok (requestSeq (selectReq z i ov acc r)) := by
  let env : Row := [("活卡",coord r),("请求",requestSeq acc),("目标",inZone z i xs ov)]
  have arg : eval lib s env (.pair (.var "活卡") (.second (.second (.second (.var "目标"))))) =
      .ok (.pair (coord r) (coords ov)) := by
    simp only [E.pair,E.second,eval]
    rfl
  have pos := (eval_at_call arg hl).trans (location_exact ds s r ov)
  have zone : eval lib s env (.first (.var "目标")) = .ok (areaV z) := by
    simp only [E.first,eval]
    rfl
  have h := eval_at_bin .eq pos zone
  change _ = Except.ok (V.b (V.key "区域" (effectivePos ov r) == V.key "区域" z)) at h
  rw [key_test] at h
  unfold gatherBody E.eq
  rw [eval_cond h]
  unfold selectReq
  cases (effectivePos ov r == z) <;> simp only [E.cat,E.one,E.pair,E.first,E.second,eval] <;> rfl

private theorem gather_rows (lib ds : Library) (s : Snapshot) (z : String) (i : Nat)
    (xs ov ys : List Coord) (acc : List V)
    (hl : locate location.key lib = some (location,ds)) :
    (ys.map coord).foldlM (fun a x => eval lib s
      [("活卡",x),("请求",a),("目标",inZone z i xs ov)] gatherBody) (requestSeq acc) =
      .ok (requestSeq (ys.foldl (selectReq z i ov) acc)) := by
  induction ys generalizing acc with
  | nil => rfl
  | cons r ys ih =>
    simp only [List.map_cons,List.foldlM_cons,List.foldl_cons,gather_step lib ds s z i xs ov r acc hl]
    exact ih _

theorem gather_filter (z : String) (i : Nat) (ov xs : List Coord) (acc : List V) :
    xs.foldl (selectReq z i ov) acc =
      acc ++ (xs.filter (fun r => effectivePos ov r == z)).map (actorReq i) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,selectReq,List.filter_cons]
    split <;> simp

theorem gather_exact (lib ds : Library) (s : Snapshot) (z : String) (i : Nat) (xs ov : List Coord)
    (hl : locate location.key lib = some (location,ds)) :
    eval lib s [("目标",inZone z i xs ov)] gather.body =
      .ok (requestSeq ((xs.filter (fun r => effectivePos ov r == z)).map (actorReq i))) := by
  have h := gather_rows lib ds s z i xs ov xs [] hl
  rw [gather_filter,List.nil_append] at h
  simp only [gather,E.first,E.second,E.empty,eval]
  exact h

def stratified (r i : Nat) (xs : List V) :=
  (if 1 ≤ r then xs else []) ++ (if 2 ≤ r then [heroReq i] else [])

theorem level_exact (lib : Library) (s : Snapshot) (r i : Nat) (xs : List V) :
    eval lib s [("分层",.pair (.n r) (.pair (.n i) (requestSeq xs)))] level.body =
      .ok (.pack .bag requestTy (stratified r i xs)) := by
  have h (k : Nat) : eval lib s [("分层",.pair (.n r) (.pair (.n i) (requestSeq xs)))]
      (.bin .le (.n k) (.first (.var "分层"))) = .ok (.b (decide (k ≤ r))) := by
    simp only [E.n,E.first,eval]
    rfl
  simp only [level,E.cat]
  rw [eval,eval,eval_cond (h 1),eval_cond (h 2)]
  simp only [stratified,decide_eq_true_eq,E.first,E.second,E.empty,E.one,E.pair,eval]
  split <;> split <;> rfl

theorem level_perm (r i : Nat) {xs ys : List V} (h : xs.Perm ys) :
    (stratified r i xs).Perm (stratified r i ys) := by
  unfold stratified
  apply List.Perm.append_right
  split <;> simp [h]

end Rule.Death
