import Finite.DeathArea

/-! G2 版图密谋及 LL.R2。输入含实际位置、事件虚位、密谋、绝望与希望。
    证明由实际位置求修正，虚位只改变 G10 的命中集合。 -/
namespace Rule.Death
open Neighborhood
set_option maxRecDepth 4096

abbrev Stock := String × Nat
abbrev Correction := String × Nat × Nat
def stockRow (x : Stock) := V.pair (areaV x.1) (.n x.2)
def counts (p : Nat × Nat) := V.pair (.n p.1) (.n p.2)
def modRow (x : Correction) := V.pair (cardV x.1) (counts x.2)
structure Plan where
  active : List Coord
  virtual : List Coord
  stock : List Stock
  enabled : Bool
  adjustments : List Correction

def Plan.board (p : Plan) : V :=
  .pair (coords p.active) (.pair (coords p.virtual)
    (.pair (.many .seq (.pair area .nat) (p.stock.map stockRow))
      (.pair (.b p.enabled) (.many .seq (.pair card (.pair .nat .nat)) (p.adjustments.map modRow)))))

def Plan.arg (p : Plan) (z : String) := V.pair (areaV z) p.board
def sumBase (z : String) (n : Nat) (x : Stock) :=
  n + if x.1 == z then x.2 else 0
def accumulate (xs : List Coord) (z : String) (p : Nat × Nat) (c : Correction) :=
  if (c.1,z) ∈ xs then (p.1 + c.2.1,p.2 + c.2.2) else p
def Plan.base (p : Plan) (z : String) := p.stock.foldl (sumBase z) 0
def Plan.correction (p : Plan) (z : String) :=
  p.adjustments.foldl (accumulate p.active z) (0,0)
def Plan.effective (p : Plan) (z : String) :=
  if p.enabled then p.base z + (p.correction z).1 - (p.correction z).2 else p.base z

theorem eval_at_bind {lib s env name body x v} (hx : eval lib s env x = .ok v) :
    eval lib s env (.bind name x body) = eval lib s ((name,v)::env) body := by
  rw [eval,hx]
  rfl

theorem eval_at_fold {lib s env name acc body expr init t vs v}
    (hx : eval lib s env expr = .ok (.many .seq t vs))
    (hz : eval lib s env init = .ok v) :
    eval lib s env (.fold name acc expr init body) =
      vs.foldlM (fun a x => eval lib s ((name,x)::(acc,a)::env) body) v := by
  rw [eval,hx,hz]
  rfl

private theorem base_step (lib : Library) (s : Snapshot) (z : String) (p : Plan)
    (env : Row) (henv : env.lookup "盘" = some (p.arg z)) (x : Stock) (n : Nat) :
    eval lib s (("格",stockRow x)::("总密",.n n)::env) baseBody =
      .ok (.n (sumBase z n x)) := by
  have h : eval lib s (("格",stockRow x)::("总密",.n n)::env)
      (.eq (.first (.var "格")) (.first (.var "盘"))) = .ok (.b (x.1 == z)) := by
    have hh : eval lib s (("格",stockRow x)::("总密",.n n)::env) (.var "盘") =
        .ok (p.arg z) := by
      rw [eval]
      change need _ (env.lookup "盘") = _
      rw [henv]
      rfl
    have hg : eval lib s (("格",stockRow x)::("总密",.n n)::env) (.first (.var "格")) =
        .ok (areaV x.1) := by simp only [E.first,eval]; rfl
    have hz : eval lib s (("格",stockRow x)::("总密",.n n)::env) (.first (.var "盘")) =
        .ok (areaV z) := eval_at_un .fst hh
    rw [← key_test "区域"]
    exact eval_at_bin .eq hg hz
  unfold baseBody sumBase
  rw [eval,eval_cond h]
  cases (x.1 == z) <;> simp only [E.second,E.n,eval] <;> rfl

private theorem base_rows (lib : Library) (s : Snapshot) (z : String) (p : Plan)
    (env : Row) (henv : env.lookup "盘" = some (p.arg z)) (xs : List Stock) (n : Nat) :
    (xs.map stockRow).foldlM (fun a x => eval lib s (("格",x)::("总密",a)::env) baseBody)
      (.n n) = .ok (.n (xs.foldl (sumBase z) n)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldlM_cons,List.foldl_cons,base_step lib s z p env henv]
    exact ih _

theorem base_exact (lib : Library) (s : Snapshot) (z : String) (p : Plan)
    (env : Row) (henv : env.lookup "盘" = some (p.arg z)) :
    eval lib s env baseCount = .ok (.n (p.base z)) := by
  have h : eval lib s env (.first (.second (.second (.second (.var "盘"))))) =
      .ok (.many .seq (.pair area .nat) (p.stock.map stockRow)) := by
    simp only [E.first,E.second,eval,henv]
    rfl
  have init : eval lib s env (.n 0) = .ok (.n 0) := by rw [E.n,eval]; rfl
  unfold baseCount
  rw [eval_at_fold h init]
  exact base_rows lib s z p env henv p.stock 0

private theorem contains_actual (xs : List Coord) (a z : String) :
    (xs.map coord).contains (.pair (cardV a) (areaV z)) = decide ((a,z) ∈ xs) := by
  apply Bool.eq_iff_iff.mpr
  simp [coord,cardV,areaV,List.mem_map]

private theorem adjust_step (lib : Library) (s : Snapshot) (z : String) (p : Plan)
    (c : Correction) (n : Nat × Nat) :
    eval lib s [("实物",modRow c),("两项",counts n),("盘",p.arg z)] adjustBody =
      .ok (counts (accumulate p.active z n c)) := by
  have h : eval lib s [("实物",modRow c),("两项",counts n),("盘",p.arg z)]
      (.has (.first (.second (.var "盘"))) (.pair (.first (.var "实物")) (.first (.var "盘")))) =
        .ok (.b (decide ((c.1,z) ∈ p.active))) := by
    rw [← contains_actual]
    simp only [E.has,E.first,E.second,E.pair,eval]
    rfl
  unfold adjustBody accumulate
  rw [eval_cond h]
  simp only [decide_eq_true_eq]
  split <;> simp only [E.first,E.second,E.pair,eval] <;> rfl

private theorem adjust_rows (lib : Library) (s : Snapshot) (z : String) (p : Plan)
    (xs : List Correction) (n : Nat × Nat) :
    (xs.map modRow).foldlM (fun a x => eval lib s
      [("实物",x),("两项",a),("盘",p.arg z)] adjustBody) (counts n) =
      .ok (counts (xs.foldl (accumulate p.active z) n)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldlM_cons,List.foldl_cons,adjust_step]
    exact ih _

theorem correction_exact (lib : Library) (s : Snapshot) (z : String) (p : Plan) :
    eval lib s [("盘",p.arg z)] correctionCount = .ok (counts (p.correction z)) := by
  simp only [correctionCount,E.first,E.second,E.pair,E.n,eval]
  exact adjust_rows lib s z p p.adjustments (0,0)

theorem plot_exact (lib : Library) (s : Snapshot) (z : String) (p : Plan) :
    eval lib s [("盘",p.arg z)] plot.body = .ok (.n (p.effective z)) := by
  have h : eval lib s [("盘",p.arg z)] (.first (.second (.second (.second (.second (.var "盘")))))) =
      .ok (.b p.enabled) := by simp only [E.first,E.second,eval]; rfl
  simp only [plot, Plan.effective]
  rw [eval_cond h]
  split
  · rw [eval_at_bind (correction_exact lib s z p)]
    have hbase := base_exact lib s z p [("修正",counts (p.correction z)),("盘",p.arg z)] rfl
    rw [eval,eval,hbase]
    simp only [E.first,E.second,eval]
    rfl
  · exact base_exact lib s z p _ rfl

theorem no_virtual_adjustment (p : Plan) (ov : List Coord) (z : String) :
    ({p with virtual := ov}).effective z = p.effective z := rfl

def Plan.targets (p : Plan) (z : String) (i : Nat) :=
  (p.active.filter (fun r => effectivePos p.virtual r == z)).map (actorReq i)
def Plan.requests (p : Plan) (z : String) (i : Nat) :=
  stratified (p.effective z) i (p.targets z i)
def Plan.params (p : Plan) (z : String) (i : Nat) :=
  V.pair (areaV z) (.pair (.n i) p.board)

theorem area_exact (lib ld gd pd xd : Library) (s : Snapshot) (z : String) (i : Nat) (p : Plan)
    (levelAt : locate level.key lib = some (level,ld))
    (gatherAt : locate gather.key lib = some (gather,gd))
    (plotAt : locate plot.key lib = some (plot,pd))
    (posAt : locate location.key gd = some (location,xd)) :
    eval lib s [("绑定",p.params z i)] areaEffect.body =
      .ok (.pack .bag requestTy (p.requests z i)) := by
  let env : Row := [("绑定",p.params z i)]
  let arg := E.var "绑定"
  let board := arg.second.second
  have hp : eval lib s env (.pair arg.first board) = .ok (p.arg z) := by
    simp only [arg,board,E.pair,E.first,E.second,eval]
    rfl
  have hi : eval lib s env arg.second.first = .ok (.n i) := by
    simp only [arg,E.first,E.second,eval]
    rfl
  have hg : eval lib s env (.pair arg.first
      (.pair arg.second.first (.pair board.first board.second.first))) =
      .ok (inZone z i p.active p.virtual) := by
    simp only [arg,board,E.pair,E.first,E.second,eval]
    rfl
  have h1 := (eval_at_call hp plotAt).trans (plot_exact pd s z p)
  have h2 := (eval_at_call hg gatherAt).trans (gather_exact gd xd s z i p.active p.virtual posAt)
  have h3 : eval lib s env (.pair arg.second.first (.call gather.key
      (.pair arg.first (.pair arg.second.first (.pair board.first board.second.first))))) =
      .ok (.pair (.n i) (requestSeq (p.targets z i))) := eval_at_bin .pair hi h2
  have h4 : eval lib s env (.pair (.call plot.key (.pair arg.first board))
      (.pair arg.second.first (.call gather.key
      (.pair arg.first (.pair arg.second.first (.pair board.first board.second.first)))))) =
      .ok (.pair (.n (p.effective z)) (.pair (.n i) (requestSeq (p.targets z i)))) :=
    eval_at_bin .pair h1 h3
  exact (eval_at_call h4 levelAt).trans (level_exact ld s (p.effective z) i (p.targets z i))

theorem instance_exact (lib : Library) (s : Snapshot) (b : Binding) (i : Nat) (p : Plan) :
    eval ([areaEffect,level,gather,location,plot] ++ lib) s [("批",.pair (.n i) p.board)]
      (effect b).body = .ok (.pack .bag requestTy (p.requests b.zone i)) := by
  have arg : eval ([areaEffect,level,gather,location,plot] ++ lib) s [("批",.pair (.n i) p.board)]
      (.pair (.key "区域" b.zone) (.var "批")) = .ok (p.params b.zone i) := by
    simp only [E.pair,E.key,eval]
    rfl
  have h : locate areaEffect.key ([areaEffect,level,gather,location,plot] ++ lib) =
      some (areaEffect,[level,gather,location,plot] ++ lib) := rfl
  exact (eval_at_call arg h).trans
    (area_exact _ ([gather,location,plot] ++ lib) ([location,plot] ++ lib) lib
      ([plot] ++ lib) s b.zone i p rfl rfl rfl rfl)

end Rule.Death
