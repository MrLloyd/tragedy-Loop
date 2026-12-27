import Rules.DealSafetyOrder
import Rules.Fixed

namespace Rule.Deal.Evidence
open Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

/-- 以下投影只用于归纳证明。核验所有真实节点及其每个出口。 -/
inductive Stage where
  | outside | ready | one | two | three | laid | revealed
  deriving DecidableEq, Repr

inductive Change where
  | unchanged | deal | grant | host | player0 | player1 | player2 | reveal | clear
  deriving DecidableEq, Repr

def stage (key : String) : Stage :=
  if ["首队长","轮前","手下初区","字母","商议","复原","整组推理","决战准备","答题","判定"].contains key then
    .outside
  else if ["方向","方向提交","方向尾","邪教","增加","增加提交","增加尾","减少","减少提交","减少尾","回收"].contains key then
    .revealed
  else if key == "放置0" then .one
  else if key == "放置1" then .two
  else if key == "放置2" then .three
  else if key == "翻开" then .laid
  else .ready

def writer (key : String) : Change :=
  if key == "复原" then .deal
  else if key == "友好提交" then .grant
  else if key == "后手放置" then .host
  else if key == "放置0" then .player0
  else if key == "放置1" then .player1
  else if key == "放置2" then .player2
  else if key == "翻开" then .reveal
  else if key == "回收" then .clear
  else .unchanged

def callTo (root : String) : String × E → Bool
  | (key,.call name (.lit (.b true))) => key == "zones" && name == root
  | _ => false

def callsZone (n : Node) (point : Nat) (name : String) :=
  n.point == point && n.effect.patch.any (callTo name)

def patchShape (n : Node) : Bool :=
  match writer n.key with
  | .unchanged => !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "zones"
  | .deal => callsZone n 6 "G6.发牌"
  | .grant => n.effect.pre.isEmpty && callsZone n 203 "G7.回手"
  | .reveal => n.effect.pre.isEmpty && callsZone n 21 "G6.翻开"
  | .clear => n.effect.pre.isEmpty && callsZone n 32 "G6.回收"
  | _ => !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "leader"

def allowed (k : String) (dst : Target) : Bool :=
  match dst with
  | .nested => false
  | .done => writer k == .unchanged
  | .jump next =>
    match writer k with
    | .unchanged =>
      stage next == .outside ||
        (stage k == .ready && stage next == .ready) ||
        (stage k == .revealed && stage next == .revealed)
    | .deal | .grant | .clear => stage next == .ready
    | .host => stage next == .one
    | .player0 => stage next == .two
    | .player1 => stage next == .three
    | .player2 => stage next == .laid
    | .reveal => stage next == .revealed

def nodeOK (n : Node) :=
  patchShape n && n.effect.exits.all (fun e => allowed n.key (target e.2))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem node_checks : Round.program.nodes.all nodeOK = true := by decide +kernel

theorem actual_shape {n : Node} (mem : n ∈ Round.program.nodes) :
    patchShape n = true ∧ ∀ g out, (g,out) ∈ n.effect.exits →
      allowed n.key (target out) = true := by
  obtain ⟨shape,arcs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp node_checks _ mem)
  exact ⟨shape,fun g out h => List.all_eq_true.mp arcs (g,out) h⟩

theorem calls_zone {n pt name} (h : callsZone n pt name = true) :
    n.point = pt ∧ ("zones",Casting.expr name) ∈ n.effect.patch := by
  obtain ⟨point,any⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨k,x⟩,mem,hit⟩ := List.any_eq_true.mp any
  cases x <;> try contradiction
  rename_i n arg
  cases arg <;> try contradiction
  rename_i raw
  cases raw <;> try contradiction
  rename_i flag
  cases flag <;> try contradiction
  simp [callTo] at hit
  obtain ⟨rfl,rfl⟩ := hit
  exact ⟨beq_iff_eq.mp point,mem⟩

end Rule.Deal.Evidence
