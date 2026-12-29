import Rules.StateView
import Rules.Neighborhood
import Space.CostExpand
open Lean
namespace Rule.Driver
open Machine Protocol

structure Session where
  config : Json
  state : State
  labels : Array Json
abbrev Sessions := Array Session
abbrev Reply := Result (Sessions × Json)

def rowJson (h : StateView.Prefix) (r : Row) (pc : Control.Cursor) :=
  Json.mkObj (StateView.columns h r pc ++ r.map fun (k,u) => (k,render u))
def cursor : Control.Cursor → Json
  | .live (.run f) _ => .str f.address
  | .finish a as => Json.mkObj [("winner",toJson (a::as))]
  | .live _ _ => .str "待返回"

def detail (h : StateView.Prefix) (r : Row) (pc : Control.Cursor) (core : Bool) :=
  let raw := (rowJson h r pc).setObjVal! "pc" (cursor pc)
  if core then StateView.core raw r pc else raw

def entry (h : StateView.Prefix) (e : Machine.Event) (j : Json) (core := false) :=
  Json.mkObj [("messages",toJson e.messages),("label",j),("after",detail h e.after e.next core)]

def save (ss : Sessions) (s : Session) : Sessions × Json :=
  let last := s.state.log.getLast?.map fun e => entry (StateView.read s.state.log) e (s.labels.back?.getD .null)
  (ss.push s,Json.mkObj [("id",toJson ss.size),("entry",last.getD .null)])

def requireNormal (p : Program) (s : State) : Result Normal := do
  need "终局无边" (← normalize p s)

def pushWire (p : Program) (s : Session) (j : Json) : Result Session := do
  let n ← requireNormal p s.state
  let l ← parseLabel n j
  let child ← dispatch p s.state l (some n)
  return {s with state := child,labels := s.labels.push j}

def advance (p : Program) (s : Session) : Result Session := do
  match Space.Cost.advance p s.state with
  | .error (n,why) => throw s!"{n} {why}"
  | .ok run =>
    let autos := Array.replicate run.labels.length (toJson Wire.auto)
    return {s with state := run.state,labels := s.labels ++ autos}

def run (p : Program) (s : Session) (items : List Json) (fill : Bool) : Result Session := do
  let mut t := s
  if fill then t ← advance p s
  for j in items do
    if fill && sameWire j (toJson Wire.auto) then throw s!"{t.state.log.length} 只接受选择或抽取"
    t ← (pushWire p t j).mapError fun e => s!"{t.state.log.length} {e}"
    if fill then t ← advance p t
  return t

def inspect (p : Program) (s : State) (compact : Bool) : Result Json := do
  if compact then
    if let some n ← normalize p s then
      if let .cross (.choose a xs) (.inject b ys) := n.dom then
        let .pick g := n.mode | throw "放置无控制席"
        return Json.mkObj [("mode",.str "选"),("group",toJson g),("discussion",toJson n.discussion),
          ("hands",toJson (← (Space.Domain.choose a xs).enumerate.mapM (fun r => r.mapM encodeCard))),
          ("positions",toJson (← (Space.Domain.inject b ys).enumerate.mapM (fun r => r.mapM atom)))]
  menu p s

def solitude (p : Program) (j : Json) : Result Json := do
  let m ← j.getObjValAs? String "scope"
  let holder ← j.getObjValAs? String "holder"
  let board ← j.getObjValAs? (List (String × String)) "living"
  let d ← need "无此独处绑定" (Neighborhood.bindings.find? (·.scope == m))
  let input := V.pair (.key "卡" holder) (.many .seq Deal.locT (board.map fun (a,z) => .pair (.key "卡" a) (.key "区域" z)))
  let .many .bag _ rows ← eval p.library ⟨[],[],[],[]⟩ [] (.call (d.source ++ "/能力1") (.lit input))
    | throw "请求类型"
  match rows with
  | [] => return .null
  | [.pair (.pair a b) (.pair x y)] => return toJson (← [a,b,x,y].mapM atom)
  | _ => throw "独处结果不唯一"

def handle (p : Program) (extra : Row) (policy : Policy) (ss : Sessions) (j : Json) : Reply := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "audit" =>
    verify p
    inspectPolicy p policy
    let _ ← Space.Cost.certify p
    return (ss,Json.mkObj [("nodes",toJson p.nodes.length),("roots",toJson p.library.length)])
  | "compatible" =>
    let xs ← j.getObjValAs? (List (String × String × String)) "moves"
    let a := V.many .seq Deal.locT (xs.map fun (_,x,z) => .pair (.key "卡" x) (.key "区域" z))
    return (ss,render (← eval p.library ⟨[],[],[],[]⟩ [] (.call "G2.相容" (.lit a))))
  | "solitude" => return (ss,← solitude p j)
  | "validate" | "initialize" =>
    let c ← j.getObjVal? "config"
    if op == "validate" then
      let _ ← Casting.parse c
      return (ss,.bool true)
    return save ss ⟨c,← Flow.beginGame p extra c,#[]⟩
  | _ => pure ()
  let id ← j.getObjValAs? Nat "id"
  let s ← need "句柄无效" ss[id]?
  let t := s.state
  match op with
  | "effective" => return (ss,← menu p t policy)
  | "effectivePage" =>
    let some n ← effective p t policy | return (ss,.arr #[])
    let page := n.page (← j.getObjValAs? Nat "offset") (← j.getObjValAs? Nat "size")
    return (ss,toJson (← page.mapM (wireOf n)))
  | "enabled" | "domain" => return (ss,← inspect p t (op == "domain"))
  | "page" | "successors" =>
    let offset ← j.getObjValAs? Nat "offset"
    let size ← j.getObjValAs? Nat "size"
    let some n ← normalize p t | return (ss,.arr #[])
    let page := n.page offset size
    if op == "page" then return (ss,toJson (← page.mapM (wireOf n)))
    let mut children := #[]
    let mut states := ss
    for l in page do
      let r ← dispatch p t l (some n)
      let (ss',data) := save states {s with state := r,labels := s.labels.push (toJson (← wireOf n l))}
      states := ss'
      children := children.push data
    return (states,.arr children)
  | "step" => return save ss (← pushWire p s (← j.getObjVal? "label"))
  | "observeGrouped" =>
    let a ← j.getObjValAs? String "audience"
    let allowed := (j.getObjValAs? Bool "authorized").toOption.getD false
    let len ← if (j.getObjVal? "length").isOk then j.getObjValAs? Nat "length" else pure t.log.length
    return (ss,← groupedView p t s.config a allowed len)
  | "observe" =>
    let i ← j.getObjValAs? String "seat"
    let len ← if (j.getObjVal? "length").toOption.isSome then j.getObjValAs? Nat "length" else pure t.log.length
    return (ss,← view p t s.config i len)
  | "state" =>
    let core := (j.getObjValAs? String "layout").toOption == some "core"
    let mut h : StateView.Prefix := {}
    let mut log := #[]
    for e in t.log, j in s.labels do
      h := StateView.append h e
      log := log.push (entry h e j core)
    return (ss,Json.mkObj [("now",detail h t.now t.pc core),("log",toJson log),
      ("config",projectConfig s.config)])
  | "outcome" => return (ss,toJson (outcome t))
  | "replay" | "expand" =>
    let items ← j.getObjValAs? (List Json) "labels"
    let u ← run p s items (op == "expand")
    let (ss',data) := save ss u
    if op == "replay" then return (ss',data)
    return (ss',Json.mkObj [("result",data),("labels",toJson (u.labels.toList.drop s.labels.size))])
  | _ => throw "未登记协议操作"

def serve (p : Program) (extra : Row) (policy : Policy := []) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut ss : Sessions := #[]
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= handle p extra policy ss with
    | .ok (updated,v) =>
      ss := updated
      output.putStrLn (Json.mkObj [("ok",v)]).compress
    | .error e => output.putStrLn (Json.mkObj [("error",.str e)]).compress
    output.flush
end Rule.Driver

