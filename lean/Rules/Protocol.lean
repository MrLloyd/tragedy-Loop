import Rules.Flow
import Calculus.Policy
open Lean
namespace Rule.Protocol
open Machine

inductive Arg where
  | leader (i : Nat)
  | area (z : String)
  | vote (giveUp : Bool)
  | answer (key : String × String) (role : String)
  | play (cards : List (String × Nat)) (targets : List String)
  | choice (name : String) (args : List String)
  deriving DecidableEq, ToJson, FromJson, Repr

inductive Wire where
  | auto
  | pick (group : Seats) (arg : Arg)
  | draw (order : String)
  deriving DecidableEq, ToJson, FromJson, Repr

def encodeCard : V → Result (String × Nat)
  | .pair _ (.pair (.key "牌" k) (.n i)) => .ok (k,i)
  | _ => .error "牌格式"

def atom : V → Result String
  | .key _ val => .ok val
  | _ => .error "非键"

def encodeArg (n : Normal) (vs : List V) : Result Arg := do
  match n.node.wire,vs with
  | "leader",[.key "席" who] => return .leader (← need "席号" who.toNat?)
  | "vote",[.b b] => return .vote b
  | "area",[.key "区域" z] => return .area z
  | "answer",[.pair (.pair (.key "卡" a) (.key "文本" k)) (.key "身份" r)] => return .answer (a,k) r
  | "play",xs =>
    let .separate width .. := n.binding | throw "配对形状"
    return .play (← (xs.take width).mapM encodeCard) (← (xs.drop width).mapM atom)
  | "choice",[.pair (.key "文本" k) values] => return .choice k (← keys "文本" values)
  | "deduction",xs => return .choice "推理" (← xs.mapM atom)
  | "isolate",xs => return .choice "孤守" (← xs.mapM atom)
  | _,_ => throw (n.node.key ++ " 标签形状错误")

def wireOf (n : Normal) (l : Label) : Result Wire := do
  match l.mode with
  | .auto => return .auto
  | .draw =>
    let [x] := l.values | throw "抽取形状"
    return .draw (← atom x)
  | .pick g => return .pick g (← encodeArg n l.values)

def decodeArg (who : Seats) : Arg → Result (List V)
  | .leader i => .ok [.key "席" (toString i)]
  | .area z => .ok [.key "区域" z]
  | .vote b => .ok [.b b]
  | .answer (k,t) r => .ok [.pair (.pair (.key "卡" k) (.key "文本" t)) (.key "身份" r)]
  | .play cards targets => do
    let [g] := who | throw "单席牌"
    return cards.map (fun (k,i) => V.pair (.key "席" g) (.pair (.key "牌" k) (.n i))) ++ targets.map (.key "位置" ·)
  | .choice k args => .ok [.pair (.key "文本" k) (.many .seq textT (args.map (V.key "文本")))]

/-- 字符串标签直接按文本比较，使自动补入的标签可由内核检验往返。 -/
def sameWire : Json → Json → Bool
  | .str a, .str b => a == b
  | a, b => a == b

def parseLabel (n : Normal) (j : Json) : Result Label := do
  let w : Wire ← fromJson? j
  let l : Label ← match w with
    | .auto => pure ⟨.auto,[]⟩
    | .draw order => pure ⟨.draw,[.key "文本" order]⟩
    | .pick g a => do
      let vs ← match a with
        | .choice _ args =>
          if n.node.wire == "deduction" then pure (args.map (V.key "卡"))
          else if n.node.wire == "isolate" then pure (args.map (V.key "区域")) else decodeArg g a
        | _ => decodeArg g a
      pure ⟨.pick g,vs⟩
  if !sameWire (toJson (← wireOf n l)) j then throw "标签编码不规范"
  return l

def render (v : V) : Json :=
  match v with
  | .b b => .bool b
  | .n n => toJson n
  | .key _ s => .str s
  | .pair x y => .arr #[render x,render y]
  | .many _ _ xs => .arr (xs.attach.map (fun x => render x.val)).toArray
  | .null _ => .null
  | .just x => render x
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals try omega
  have h := List.sizeOf_lt_of_mem x.property
  omega

def projectConfig (j : Json) : Json :=
  let x := (j.getObjVal? "extra").toOption.getD .null
  let extra := Json.mkObj (Casting.extras.map fun (k,_) => (k,(x.getObjVal? k).toOption.getD .null))
  (j.setObjVal! "extra" extra).setObjVal! "d" ((j.getObjVal? "d").toOption.getD .null)

def first (p : Program) (s : State) (config : Json) (i : String) : Result Json := do
  let snap := restrict p.schema 0 (snapshot s)
  let run := eval p.library snap []
  let secret ← truth (← run (.call "F4.秘密许可" (.key "席" i)))
  let vals ← [("m","m"),("talk","talk"),("loops","loops"),("days","days"),("d","d")].mapM
    fun (k,f) => do return (k,render (← run (.field .now f)))
  let data ← [("calendar","F4.公开日历"),("rules","F4.公开规则"),("roles","F4.公开身份"),
    ("incidents","F4.公开事件")].mapM fun (k,f) => do return (k,render (← run (Casting.expr f)))
  return Json.mkObj (("secret",if secret then projectConfig config else .null)::vals ++ data)

def view (p : Program) (s : State) (config : Json) (seat : String) (len : Nat) : Result Json := do
  let valid ← seats Constants.seats
  if seat ∉ valid then throw "席号无效"
  let ms ← need "前缀无效" (observe s seat len)
  return Json.mkObj [("initial",← first p s config seat),("messages",toJson ms)]

/-- F4 只计授权列中实际收到的选择回执。先投影再删零，整步齐参不拆分。 -/
def choiceGroups (ids : Seats) (events : List Event) : List (List Nat) :=
  events.filterMap fun e =>
    let counts := ids.map fun i => (project i e.messages).countP (fun m => m.1 == "选择")
    if counts.any (· != 0) then some counts else none

def groupedView (p : Program) (s : State) (config : Json) (audience : String)
    (authorized : Bool) (len : Nat) : Result Json := do
  let people := ["0","1","2"]
  let ids ← if audience == "joint" && authorized then pure people
    else if people.contains audience then pure [audience]
    else throw "须指定主人公单席或明示三席授权"
  let views ← ids.mapM fun i => view p s config i len
  return Json.mkObj [("views",toJson views),("choiceGroups",toJson (choiceGroups ids (s.log.take len)))]

def menu (p : Program) (s : State) (policy : Policy := []) : Result Json := do
  let i ← effective p s policy
  let (mode,g,t,ls) ← match i with
    | none => pure ("终局",[],[],[])
    | some n => do
      let (m,g) := match n.mode with
        | .auto => ("自动",[])
        | .draw => ("抽",[])
        | .pick who => ("选",who)
      pure (m,g,n.discussion,← n.labels.mapM (wireOf n))
  return Json.mkObj [("mode",.str mode),("group",toJson g),("discussion",toJson t),("labels",toJson ls)]

def takeStep (p : Program) (s : State) (j : Json) : Result State := do
  let some n ← normalize p s | throw "终局"
  let l ← parseLabel n j
  step p s l

end Rule.Protocol
