import Inverse.Incremental

/-! 仅为原始路径选择试探顺序。任何建议都须再经正式 step 与终点观察核验。
    观察缺项、目标不一致或试探失败均不得据此删去后备路径。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse

namespace Guide

private abbrev Trace := List Observation.Message
private abbrev Views := List (String × Trace)

/-- 同一条边在不同席可能有不同条数。只取授权席位在这条假设路径上的各自偏移。 -/
private def pending (a : Audience) (h : String) (s : State) : Option Views := do
  let j ← (Json.parse h).toOption
  a.seats.mapM fun seat => do
    let view ← match a with
      | .team => do
        let vs ← j.getArr?.toOption
        let i ← seat.toNat?
        vs[i]?
      | _ => some j
    let msgs ← (view.getObjValAs? Trace "messages").toOption
    let past ← observe s seat s.log.length
    return (seat,msgs.drop past.length)

private def rows : Observation.Message → List (List String)
  | ("盘面",vs) => vs.splitBy (fun x _ => x != ";")
  | _ => []

private def message (ms : Trace) (name : String) : Option (List String) :=
  (ms.find? fun m => m.1 == name).map Prod.snd

private def letters (views : Views) : Option (List V) := do
  let (order,_) ← Finale.orders.find? fun (_,xs) => views.all fun (seat,ms) =>
    match message ms "字母",seat.toNat? with
    | some [v],some i => xs[i]? == some v
    | _,_ => false
  return [.key "文本" order]

private structure Hint where
  target : String
  face : Option String
  serial : Option Nat

private def privatePlays : List String → Option (List Hint)
  | [] => some []
  | k::i::z::xs => do
    let serial ← i.toNat?
    return ⟨z,some k,some serial⟩ :: (← privatePlays xs)
  | _ => none

/-- 牌背不承诺牌面。优先看原主本次收到的暗置私信，其次看同一次放置之后的翻开。 -/
private def hints (owner : String) (views : Views) (ms : Trace) : List Hint := Id.run do
  if let some mine := views.lookup owner then
    if let some ("暗置",xs) := mine[1]? then
      if let some cards := privatePlays xs then return cards
  let some first := ms.head? | return []
  let backs := (rows first).filterMap fun
    | ["放置",who,z,"=","背",";"] => if who == owner then some z else none
    | _ => none
  let changes := ms.tail.flatMap rows
  return backs.map fun z =>
    let face := changes.findSome? fun
      | ["放置",who,x,"=",k,";"] => if who == owner && x == z then some k else none
      | _ => none
    ⟨z,face,none⟩

/-- 直接在左因子上按正式实例顺序取牌，右因子跟随取出的牌重新配对。
    同名多张牌不复用实例，未知实例先试第一张。 -/
private def pairCards : List V → List Hint → List (V × V)
  | [],_ => []
  | card::cards,wants =>
    match (Protocol.encodeCard card).toOption with
    | none => pairCards cards wants
    | some (k,i) =>
      match wants.find? (fun w => w.face.all (· == k) && w.serial.all (· == i)) with
      | none => pairCards cards wants
      | some w => (card,.key "位置" w.target) ::
          pairCards cards (wants.filter fun b => b.target != w.target)

private def play (n : Normal) (views : Views) (ms : Trace) : Option (List V) := do
  let .pick [owner] := n.mode | none
  let .cross (.choose width hand) (.inject _ _) := n.dom | none
  let wants := hints owner views ms
  let pairs := pairCards hand wants
  guard (pairs.length == width)
  return pairs.map Prod.fst ++ pairs.map Prod.snd

private def tokens (s : State) (z k : String) : Nat :=
  match s.now.lookup "tokens" with
  | some (.many .seq _ xs) =>
    (xs.findSome? fun
      | .pair (.pair (.key "位置" target) (.key "种类" kind)) (.n v) =>
        if target == z && kind == k then some v else none
      | _ => none).getD 0
  | _ => 0

private def options (n : Normal) : List (List V) :=
  match n.dom with
  | .rows xs => xs
  | _ => []

private def args (name : String) : List V → Option (List String)
  | [.pair (.key "文本" action) xs] =>
    if name == action then (keys "文本" xs).toOption else none
  | _ => none

/-- 由正式能力域提供实际可用来源、次数和目标。初次优先卡来源，保留不限区域
    的副线给后一个可能的目标。虚拟发动区沿用域中的实参，不能限定卡的实位。 -/
private def power (n : Normal) (s : State) (m : Observation.Message) : Option (List V) := do
  let (z,k) ← (rows m).findSome? fun
    | ["实物",z,k,"=",v,";"] =>
      if v.toNat? == some (tokens s z k + 1) then some (z,k) else none
    | _ => none
  let matchesTarget := fun (byCard : Bool) (vs : List V) =>
    match args "能力" vs with
    | some [_,kind,origin,target] =>
      kind == k && target == z && (origin != "") == byCard
    | _ => false
  (options n).find? (matchesTarget true) <|> (options n).find? (matchesTarget false)

private def friendly (n : Normal) (views : Views) (info : List String) : Option (List V) := do
  let card::index::targets := info | none
  let param := views.findSome? fun (_,ms) => message (ms.take 2) "参数"
  (options n).find? fun vs =>
    match args "友好" vs with
    | some (who::i::_::later::xs) =>
      let params := xs ++ (if later == "" then [] else [later])
      card == who && index == i && targets.all params.contains && param.all (· == params)
    | _ => false

private def choice (n : Normal) (s : State) (views : Views) (ms : Trace) : Option (List V) := do
  let m ← ms.head?
  if n.node.key == "五任意" then
    if let some action := power n s m then return action
  if m.1 == "友好声明" then return ← friendly n views m.2
  let desired := if n.node.key == "拒绝判定" then
      (if m.1 == "拒绝" then "拒绝" else "接受")
    else "结束"
  (options n).find? (fun vs => (args desired vs).isSome)

private def pick (a : Audience) (h : String) (s : State) (n : Normal) : Option (List V) := do
  if n.mode == .auto then return []
  let views ← pending a h s
  let (_,ms) ← views.head?
  match n.node.wire with
  | "leader" =>
    let leader ← (rows (← ms.head?)).findSome? fun
      | ["队长","=",i,";"] => some i
      | _ => none
    return [.key "席" leader]
  | "vote" =>
    let [vote] ← message ms "商议" | none
    return [.b (vote == "一致放弃")]
  | "area" =>
    let z ← (ms.flatMap rows).findSome? fun
      | ["角色","手下","=",z,_,";"] => some z
      | _ => none
    return [.key "区域" z]
  | "draw" => letters views
  | "play" => play n views ms
  | "choice" => choice n s views ms
  | "answer" =>
    let [who,side,role] ← message ms "作答" | none
    return [.pair (.pair (.key "卡" who) (.key "文本" side)) (.key "身份" role)]
  | "deduction" =>
    let _::xs ← message ms "C推理" | none
    return xs.map (V.key "卡")
  | _ => none

end Guide

/-- 只给出一条当前域内的优先标签。无可用提示时取原域第一页的第一项。 -/
def suggest (a : Audience) (h : String) (s : State) (n : Normal) : Option Label :=
  let preferred := (Guide.pick a h s n).map (Label.mk n.mode)
  (preferred.filter n.accepts) <|> (n.page 0 1).head?

theorem suggest_legal {a h s n l} (e : suggest a h s n = some l) : l ∈ n.labels := by
  have fallback (p : (n.page 0 1).head? = some l) : l ∈ n.labels := by
    rw [page_exact] at p
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_head? p))
  unfold suggest at e
  cases g : (Guide.pick a h s n).map (Label.mk n.mode) with
  | none =>
    simp only [g] at e
    exact fallback e
  | some v =>
    by_cases ok : n.accepts v = true
    · simp [g,Option.filter,ok] at e
      exact e ▸ (accepts_iff _ _).mp ok
    · simp only [g,Option.filter,if_neg ok] at e
      exact fallback e

end HistoryRules
