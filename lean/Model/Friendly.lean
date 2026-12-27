import Model.Phases
namespace Forward

def abilities (a : String) :=
  ((Tables.characters.find? (·.name == a)).map Character.abilities).getD []

def Core.times (p : Core) (user a key span : String) :=
  ((p.past "完成" span).filter fun xs =>
    (span != "阶段" || xs.head? == some user) && xs[2]? == some key &&
    (xs[1]? == some a || (key == "移动" && span == "轮"))).length

def unused (p : Core) (user a : String) (i : Nat) :=
  let once := ((abilities a)[i-1]?.getD (0,false)).2
  p.times user a (toString i) (if once then "轮" else "阶段") == 0

def ignoresFriend (c : Config) (b : Board) (a : String) :=
  (traits c b a).any (·.endsWith "无视友好")

def authorized (c : Config) (b : Board) (user a : String) (i : Nat) :=
  let e := effective c b a
  let limit := ((abilities a)[i-1]?.getD (0,false)).1
  let enough := decide ((if c.m == "AHR" && b.meter.getD 0 % 2 == 1 then e.u else e.f) >= limit)
  if user != "J" then enough else
  ((traits c b a).contains "傀儡无视友好" && enough) ||
    (ignoresFriend c b a && i == 1 && ((a == "医生" && e.f >= 2) || (a == "上位存在" && e.f >= 1)))

def appraise (b : Board) (xs : List String) : List (List String) :=
  xs.zipIdx.flatMap fun (a,i) => (xs.drop (i+1)).flatMap fun t =>
    let moves := [(a,t),(t,a)].flatMap fun (x,y) =>
      (kinds.filter (b.count x · > 0)).map fun k => [x,y,k]
    if moves.isEmpty then [[a,t,""]] else moves

def parameters (c : Config) (p : Core) (user a z : String) (i : Nat) : List (List String) :=
  let b := p.board
  let near := nearAt b a z
  let others := near.erase a
  let each := fun (xs : List String) => xs.map (fun t => [t])
  let pairs := fun (xs ys : List String) => xs.flatMap (fun t => ys.map fun y => [t,y])
  let high := fun t => decide ((effective c b t).u >= (if t == "仙人" then c.extra.limit.getD 0 else limitOf t))
  match a,i with
  | "局外人",_ | "模仿犯",_ => if p.loop >= 2 then [[]] else []
  | "神灵",1 | "AI",1 => each (c.calendar.map (toString ·.day))
  | "神灵",2 | "媒体人",2 => each (near ++ (if boards.contains z then [z] else []))
  | "转校生",1 | "偶像",_ | "异界人",1 | "UP主",1 => each others
  | "手下",1 | "职员",1 | "学者",1 | "小女孩",1 | "幻想",2 | "医生",2 | "军人",2 => [[]]
  | "妹妹",1 => (others.filter (hasAttribute · "成人")).flatMap fun t =>
    (List.range (abilities t).length).filterMap fun n =>
      if unused p user t (n+1) then some [t,toString (n+1)] else none
  | "大人物",1 => each ((b.atArea (b.territory.getD "")).erase a)
  | "从者",1 | "媒体人",1 => each (b.live.erase a)
  | "幻想",1 => pairs near boards
  | "仙人",1 => each (boards ++ ["远方"])
  | "小女孩",2 => each (adjacent z)
  | "医生",1 => pairs others ["-1","1"]
  | "刑警",1 => each ((p.past "发生").filterMap (·[1]?)).eraseDups
  | "刑警",2 | "巫女",2 | "军人",1 | "临时工？",1 => each near
  | "异界人",2 => each (corpses c b z)
  | "鉴别员",1 => appraise b others
  | "鉴别员",2 => each ((boards ++ ["远方"]).flatMap (corpses c b))
  | "教主",1 => each ((b.live.erase a).filter high)
  | "教主",2 | "护士",1 => each (others.filter high)
  | "男学生",1 | "女学生",1 => each (others.filter (hasAttribute · "学生"))
  | "班长",1 => b.zones.filterMap fun (card,w) =>
    if w == .used && card.owner.name == user then some [card.kind,toString card.serial] else none
  | "情报商",1 => each ((c.rules.filter (!·.y)).map Rule.key)
  | "上位存在",1 => pairs near ["希","绝"]
  | "巫女",1 => if z == "神社" then [[]] else []
  | "大小姐",1 => if ["学校","都市"].contains z then each near else []
  | "教师",1 => pairs (near.filter (hasAttribute · "学生")) ["-1","1"]
  | "教师",2 => each (near.filter (hasAttribute · "学生"))
  | _,_ => []

def friendly (c : Config) (p : Core) (user : String) (inner : List String := []) : List Value :=
  let b := p.board
  b.live.flatMap fun a =>
    let zs := if a == "UP主" then abilityOrigins b a else [b.position a]
    (abilities a).zipIdx.flatMap fun (_,index) =>
      let i := index+1
      let key := toString i
      if !unused p user a i || (if inner.isEmpty then !authorized c b user a i else inner != [a,key])
      then [] else zs.flatMap fun z =>
        let later := if a == "仙人" then corpses c b z else
          if a == "学者" && b.meter.isSome then ["-1","1"] else []
        (parameters c p user a z i).flatMap fun args =>
          (if later.isEmpty then [""] else later).map fun t => .choice "友好" ([a,key,z,t] ++ args)

def publicTargets (c : Config) (a i later : String) (args : List String) :=
  if a == "鉴别员" && i == "1" then args.take 2 else
    (args.take 1 ++ [later]).filter fun t => c.entities.contains t || boards.contains t

def declareUse (c : Config) (p : Core) (user : String) (args : List String) (inner := false) : Change :=
  match args with
  | a::i::origin::later::params =>
    let info := a::i::publicTargets c a i later params
    let q := (p.record [⟨"声明",user::args⟩]).push [job (.friend (.refuse inner ⟨user,a,i,origin,later,params⟩))]
    (q,[announce "友好声明" info,⟨[user],"参数",params ++ (if later == "" then [] else [later])⟩])
  | _ => (p,[])

def reviving (c : Config) (a t : String) : List Request :=
  if t.contains '#' then [sub a ((t.splitOn "#").headD "") "密"] else
    ⟨a,.revive t,1⟩ :: (if a == "仙人" then [add a t "友" (c.extra.limit.getD 0)] else [])

def xTitle (c : Config) (k : String) := ((c.rules.find? (·.key == k)).map Rule.name).getD ""

def disclose (c : Config) (b : Board) (a : String) : Part :=
  let r := if a.contains '#' then (if c.y == "HSA.R1" then "丧尸" else "平民")
    else (currentRole c b a).getD ""
  if r == "忍者" && b.living a then {follow := some (.ninja a)} else reveal a r

def friendlyPart (c : Config) (p : Core) (user a i later : String) (args : List String) : Part :=
  let b := p.board
  let t := args.headD ""
  let d := args[1]?.getD ""
  let date := c.calendar.find? (toString ·.day == t)
  let gift : Part := {rs := [add a t "友"]}
  let calm : Part := {rs := [sub a t "不安"]}
  match a,i with
  | "职员",_ | "局外人",_ => disclose c b a
  | "模仿犯",_ => {messages := [announce "同身份" ((b.live.erase a).filter fun x => currentRole c b x == currentRole c b a)]}
  | "神灵","1" | "刑警","1" => {messages := [announce "当事人" [t,(date.map Day.actor).getD ""]]}
  | "神灵","2" => {rs := [sub a t "密"]}
  | "转校生",_ => if b.count t "密" > 0 then {rs := [sub a t "密",add a t "友"]} else {}
  | "临时工？",_ => {disclose c b a with rs := [add a t "友" 2]}
  | "手下",_ => {writes := [⟨"禁事件",[a]⟩]}
  | "妹妹",_ => if (friendly c p user args).isEmpty then {} else {follow := some (.delegate user t d)}
  | "AI",_ => {follow := some (.invoke ((date.map Day.title).getD ""))}
  | "大人物",_ | "巫女","2" | "教师","2" | "鉴别员","2" | "教主","2" => disclose c b t
  | "从者",_ => {writes := [⟨"保护",[t]⟩]}
  | "幻想","1" => {moves := [⟨a,t,d⟩]}
  | "幻想","2" => {writes := [⟨"移除",[a]⟩]}
  | "仙人",_ => {moves := [⟨a,a,t⟩],follow := some (.revive user later)}
  | "UP主",_ => {rs := [add a t "友",sub a t "不安"],follow := some (.transfer user t)}
  | "小女孩","1" => {writes := [⟨"取消禁行",[a]⟩]}
  | "小女孩","2" => {moves := [⟨a,a,t⟩]}
  | "医生","1" | "教师","1" => if d == "-1" then calm else {rs := [add a t "不安"]}
  | "医生","2" => {writes := [⟨"取消禁行",["住院患者"]⟩]}
  | "刑警","2" => {rs := [add a t "护"]}
  | "军人","1" => {rs := [add a t "不安" 2]}
  | "军人","2" => {writes := [⟨"军人",[]⟩]}
  | "异界人","1" => {rs := [kill a t]}
  | "异界人","2" => {rs := reviving c a t}
  | "鉴别员","1" =>
    let k := args[2]?.getD ""
    if k == "" then {} else {rs := [⟨a,.transfer (t,k) (d,k),1⟩]}
  | "学者",_ => {rs := kinds.map fun k => sub a a k (b.count a k)
              ,follow := if later == "" then none else some (.meter later)}
  | "教主","1" | "大小姐",_ | "偶像","2" => gift
  | "男学生",_ | "女学生",_ | "偶像","1" | "护士",_ => calm
  | "班长",_ => {writes := [⟨"回手",user::args⟩]}
  | "情报商",_ => {messages := [announce "声明X" [xTitle c t]],follow := if (c.x.erase t).isEmpty then none else some (.publish t)}
  | "上位存在",_ => {rs := [add a t d]}
  | "巫女","1" => {rs := [sub a "神社" "密"]}
  | "媒体人","1" => {rs := [add a t "不安"]}
  | "媒体人","2" => {rs := [add a t "密"]}
  | _,_ => {}
end Forward
