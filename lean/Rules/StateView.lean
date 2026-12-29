import Rules.Protocol

/-! F3 内部读取。只读取单步已经写好的边后值和消息，不生成标签或执行下一步。
    展开字段仍无损保留。此处不参与 F4 的逐席投影。 -/
namespace Rule.Protocol.StateView
open Lean Machine

def field (r : Row) (k : String) : Json := ((r.lookup k).map render).getD .null
def items (r : Row) (k : String) :=
  match r.lookup k with
  | some (.many _ _ xs) => xs
  | _ => []

def cardId : V → Json
  | .pair (.key _ seat) key =>
    let owner := if seat == "J" then Json.str "author" else
      Json.mkObj [("hero",Json.mkObj [("i",toJson seat.toNat?)])]
    toJson (owner,render key)
  | v => render v

def atZone : V → Option Json
  | .pair _ (.pair (.key _ "库存") _) => none
  | .pair id (.pair (.key _ z) dst) =>
    let target (k : String) := Json.mkObj [(k,Json.mkObj [("target",render dst)])]
    let tag := match z with
      | "手中" => Json.str "hand"
      | "已用" => .str "used"
      | "除外" => .str "excluded"
      | "暗置" => target "hidden"
      | "明置" => target "revealed"
      | _ => render (.pair (.key "牌区" z) dst)
    some (toJson (cardId id,tag))
  | v => some (render v)

/-- 跟随选择前读取已公示的实移。原始行的 loc 仍保存资格判定起点。 -/
def board (r : Row) := Json.mkObj
  ([("loc",field r (if (items r "settledLoc").isEmpty then "loc" else "settledLoc")),("dead",field r "dead"),("tokens",field r "tokens"),
    ("meter",field r "meter"),("territory",field r "territory"),
    ("roles",toJson ((items r "roleMap").map fun
      | .pair a (.pair x y) => toJson (render a,Json.mkObj [("front",render x),("back",render y)])
      | v => render v)),
    ("zones",toJson ((items r "zones").filterMap atZone)),
    ("placedAt",toJson ((items r "placedAt").map fun
      | .pair id sites => toJson (cardId id,render sites)
      | v => render v)),
    ("ex",toJson ((items r "attached").zipIdx.map fun (v,i) => (i+1,render v)))])

def frame (f : Control.Frame) :=
  Json.mkObj [("address",.str f.address),("env",toJson (f.env.map fun (k,v) => (k,render v)))]

def work : Control.Work → Json
  | .run f => Json.mkObj [("run",frame f)]
  | .together x xs => Json.mkObj [("together",toJson ((x::xs).map frame))]
  | .resume a b => Json.mkObj [("resume",toJson (frame a,frame b))]

def stack : Control.Cursor → List Json
  | .live x xs => (x::xs).map work
  | .finish .. => []

def named (r : Row) (keys : List String) := Json.mkObj (keys.map fun k => (k,field r k))

def date (r : Row) := Json.mkObj
  [("loop",field r "loop"),("day",field r "day"),("point",field r "phase")]

def ticket (stamp : Json) (name : String) (args : Json) :=
  toJson (stamp,Json.mkObj [("name",.str name),("args",args)])

def fresh (r t : Row) (k : String) :=
  (items t k).drop (items r k).length

def entries (before : Row) (e : Machine.Event) : List Json :=
  let r := e.after
  let emit := ticket (date r)
  let appearances := (items r "loc").filterMap fun
    | .pair a _ => if (items before "loc").any (fun
          | .pair b _ => a == b
          | _ => false) then none else some (emit "登场" (toJson [render a]))
    | _ => none
  let deaths := ((items r "dead").filter fun a => !(items before "dead").contains a).map
    fun a => emit "死亡" (toJson [render a])
  let rises := match before.lookup "meter",r.lookup "meter" with
    | some (.just (.n x)),some (.just (.n y)) =>
      if x < y then [emit "槽上升" (toJson [toString x,toString y])] else []
    | _,_ => []
  let notices := e.messages.filterMap fun m =>
    if ["拒绝","揭示","友好声明"].contains m.kind then some (emit m.kind (toJson m.args)) else none
  let incidents := (fresh before r "occurred").map fun d =>
    emit "发生" (toJson [field r "eventReal",render d,field r "eventActors"])
  let done := (fresh before r "completed").map fun v =>
    match v with
    | .many _ _ [.key _ "事件",_] => emit "事件完成" (render v)
    | _ => emit "完成" (render v)
  appearances ++ incidents ++ notices ++ deaths ++ rises ++ done

structure Due where
  fieldName : String
  source : Nat
  loop : Nat
  day : V
  point : String
  name : String

def Due.json (d : Due) := Json.mkObj
  [("source",toJson d.source),("due",Json.mkObj [("loop",toJson d.loop),("day",render d.day),
    ("point",.str d.point)]),("payload",Json.mkObj [("name",.str d.name),("args",.arr #[])])]

/-- 源边为 0 基下标。清除由边后行给出，没有在查询时复判胜负或结算。 -/
def pending (ds : List Due) (n : Nat) (r : Row) : List Due :=
  let loop := match r.lookup "loop" with | some (.n x) => x | _ => 0
  let day := (r.lookup "day").getD (.n 0)
  let flag (col name point : String) (l : Nat) (d : V) : List Due :=
    if r.lookup col == some (.b true) then
      [((ds.find? (·.fieldName == col)).getD ⟨col,n,l,d,point,name⟩)]
    else []
  let dates := items r "keyDusk"
  let old := ds.filter fun x => x.fieldName == "keyDusk" && dates.contains x.day
  let add := (dates.drop old.length).map fun x => Due.mk "keyDusk" n loop x "日末" "主死"
  old ++ add ++ flag "madNight" "主死" "日末" loop day ++
    flag "eventEnd" "立即结束" "阶段末" loop day ++ flag "dueGrant" "希望" "发牌" (loop+1) (.n 1)

structure Prefix where
  row : Row := []
  records : Array Json := #[]
  previous : Option Row := none
  next : Option Control.Cursor := none
  tasks : List Due := []
  length : Nat := 0

def append (h : Prefix) (e : Machine.Event) : Prefix :=
  let snap := match h.next with
    | some (.live (.run ⟨"快照",_⟩) _) => some e.after
    | _ => h.previous
  ⟨e.after,h.records ++ (entries h.row e).toArray,snap,some e.next,pending h.tasks h.length e.after,h.length+1⟩

def read (log : List Machine.Event) := log.foldl append ({} : Prefix)
theorem read_append (xs ys : List Machine.Event) :
    read (xs ++ ys) = ys.foldl append (read xs) := List.foldl_append

def columns (h : Prefix) (r : Row) (pc : Control.Cursor) : List (String × Json) :=
  [("board",board r),("limits",named r ["blocked","locked","free","protection","origins","hermit","soldier"]),
   ("tasks",toJson (h.tasks.map Due.json)),("records",.arr h.records),("stack",toJson (stack pc)),("prev",toJson (h.previous.map board)),
   ("lock",if (items r "winners").isEmpty then .null else field r "winners")]

def legacyPoint (r : Row) : Control.Cursor → Json
  | .finish a as => Json.mkObj [("finish",Json.mkObj [("who",toJson (a::as))])]
  | .live (.run f) _ =>
    match f.address with
    | "首队长" => .str "leader"
    | "轮前" => .str "before"
    | "手下初区" => .str "henchman"
    | "字母" => .str "letters"
    | "商议" => .str "discuss"
    | "复原" => .str "reset"
    | "决战准备" => .str "prepare"
    | "答题" => .str "answer"
    | "判定" =>
      match r.lookup "answer" with
      | some (.just (.pair k a)) => Json.mkObj [("judge",Json.mkObj [("key",render k),("role",render a)])]
      | _ => .str "active"
    | _ => .str "active"
  | _ => .str "active"

/-- 旧 Core 的入口形状。raw 保留细分地址、局部变量、来源、请求和期限。 -/
def core (raw : Json) (r : Row) (pc : Control.Cursor) : Json :=
  let l := match r.lookup "leader" with
    | some (.just (.key _ i)) => toJson i.toNat?
    | _ => .null
  let order := (items r "letters").filterMap fun | .key _ i => some i | _ => none
  let key := if order.isEmpty then Json.null else .str (String.join order)
  ((((raw.setObjVal! "raw" raw).setObjVal! "leader" l).setObjVal! "letters" key).setObjVal! "pc"
    (legacyPoint r pc))

end Rule.Protocol.StateView
