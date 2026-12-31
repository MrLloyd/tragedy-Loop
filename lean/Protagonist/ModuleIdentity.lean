import Protagonist.ModuleCycle

/-! 有权实收的声明、拒绝与揭示各自限制对应时点的读面。
    LL 在 83 先锁资格，决战和推理本身不属于查询域。 -/
namespace Joint.ModuleSupport
open Support

def titleOf (m k : String) : Option String :=
  (Make.table Rule.Constants.rules).findSome? fun
    | .pair (.key _ scope) (.pair (.key _ key) (.pair _ (.pair (.key _ title) _))) =>
      if scope == m && k == key then some title else none
    | _ => none

def reveals (p : Scope) (b : Panel) (a name : String) (role : String) : Bool :=
  name == role ||
    (role == "忍者" && b.live a && name != "平民" &&
      p.names.any fun x => (p.options x).any fun r => (p.initial x r).front == name)

/-- 盘差在普通揭示之前交付。只在同一组的临时工？自加友二时，
    用提交前的当前身份；不重写公用盘或借助其他列。 -/
def selfGift (batch delta : Read) (a : String) : Bool :=
  batch.msg == ("同时",["盘面","揭示"]) && delta.kind == "盘面" &&
    delta.post.count a "友" == delta.prior.count a "友" + 2

def Context.disclosure (c : Context) (m : String) (x : List String) (r : Read) (a : String) : Panel :=
  if m == "AHR" && x.contains "AHR.R10" && a == "临时工？" then
    match (c.column.take r.index).reverse with
    | last :: prev :: more =>
      if selfGift prev last a then last.prior
      else match more with
        | batch :: _ => if last.kind == "跟随" && selfGift batch prev a then prev.prior else r.prior
        | [] => r.prior
    | _ => r.prior
  else r.prior

def identityRows (c : Context) (p : Scope) (r : Read) : List Factor :=
  let s := r.prior
  let label := "身份/" ++ toString r.index
  match r.msg with
  | ("揭示",[a,name]) =>
    if Rule.Deal.characterNames.contains a then
      let before := c.disclosure p.m p.plan.x r a
      [(p.atRole before a (reveals p before a name)).require label]
    else [guardRow label (p.m == "HSA" && name == (if p.plan.y == "HSA.R1" then "丧尸" else "平民"))]
  | ("拒绝",[a]) =>
    [(p.atRole s a fun role => (p.ignores s a role).1 && !["局外人","模仿犯","护士"].contains a).require label]
  | ("友好声明",a :: k :: _) =>
    if s.phase == "5" && (!p.names.contains "妹妹" || a == "妹妹") then
      [(p.atRole s a fun role =>
        let flags := p.ignores s a role
        let own := k == "1" && ((a == "医生" && 2 ≤ s.friendly a) || (a == "上位存在" && 1 ≤ s.friendly a))
        flags.2.2 || (flags.1 && own)).require (label ++ "/⑤")]
    else []
  | ("同身份",xs) =>
    (s.living.erase "模仿犯").map fun a =>
      pairRow (label ++ "/同身份/" ++ a) (p.axis "模仿犯") (p.axis a) fun i j =>
        (p.read "模仿犯" i).any fun u => (p.read a j).any fun v =>
          (p.current s "模仿犯" u == p.current s a v) == xs.contains a
  | ("公开X",[title]) =>
    [guardRow label (p.plan.x.any fun k => titleOf p.m k == some title)]
  | ("X",[title]) =>
    [guardRow label (p.m == "WM" && p.plan.x.head?.bind (titleOf p.m) == some title)]
  | ("当事人",[day,a]) =>
    match day.toNat? with
    | none => []
    | some d =>
      match c.header.calendar.lookup d with
      | none => []
      | some (title,_) =>
        let ts := items p d title
        [Factor.unary label (dayAxis d ts) fun i => (readItem ts i).any (·.actor == a)]
  | _ => []

def placementRows (c : Context) (p : Scope) (r : Read) : List Factor :=
  if r.prior.phase != "2" || r.msg.1 != "盘面" then [] else
  let b := r.prior
  let tag := "G6/20/" ++ toString r.index
  let hidden := (panelRows r.msg.2).filterMap fun
    | ["放置","J",a,"=","背"] => some a
    | _ => none
  let due := p.m == "LL" && b.cycle ≤ 2 && c.notifications.any fun t =>
    t.index < r.index && t.kind == "揭示" && t.msg.2[1]? == some "密钥" &&
    t.prior.cycle == b.cycle && t.prior.day + 1 == b.day
  let count := guardRow (tag ++ "/张数") (hidden.length == (if due then 1 else 3))
  count :: ((hidden.filter Rule.Deal.characterNames.contains).map fun a =>
    (p.slot a fun base => !["狼人","预言家"].contains (p.dealt b a base)).require (tag ++ "/" ++ a))

def authorized (c : Context) (order : List String) : Bool :=
  c.letters.all fun (a,k) => a.toNat?.bind (order[·]?) == some k

/-- F1.C 资格域。先按原制作计实体，再读实希，包含候场者及死者。 -/
def qualificationNames (names : List String) : List String :=
  if names.contains "临时工" then "临时工？" :: names else names

def LLrows (c : Context) (p : Scope) (r : Read) : List Factor :=
  if p.m != "LL" then [] else
  let tag := "LL/资格/" ++ toString r.index
  let s := r.prior
  let suppressed := if p.plan.y != "LL.R5" then [] else
    ((qualificationNames p.names).filter fun a => 0 < s.count a "希").map fun a =>
      p.atRole s a (· == "关键人物")
  let excluded := fun k => p.plan.x.contains
    (if k == "A" then "LL.R10" else if k == "B" then "LL.R11" else "LL.R8")
  let orders := (Rule.Finale.orders.map Prod.snd).filter (authorized c)
  let active := suppressed.map (·.deny tag)
  if s.phase == "轮末" && r.post.phase == "C推理" then
    guardRow tag (excluded "C") :: active
  else if s.phase == "轮末" && r.post.phase == "决战准备" && excluded "C" then
    someRows tag suppressed
  else if r.msg.1 == "终局" && s.phase == "轮末" then
    let complete := r.msg.2 == ["0","1","2"]
    let ordinary := orders.any fun order =>
      let allowed := order.zipIdx.filterMap (fun (k,i) => if excluded k then none else some (toString i))
      allowed == r.msg.2
    if complete && !ordinary then someRows tag suppressed
    else guardRow tag ordinary :: (if complete then [] else active)
  else if r.msg.1 == "终局" && (s.phase == "6" || s.phase == "9") then
    let which := if s.phase == "6" then "B" else "A"
    let marks := if which == "B" then 6 ≤ s.contacts.length else 5 ≤ s.deaths.length
    let found := orders.any fun order => order.zipIdx.any fun (k,i) =>
      k == which && r.msg.2 == [toString i]
    guardRow tag (excluded which && decide marks && found) :: active
  else []

def noticeRows (c : Context) (p : Scope) (r : Read) :=
  identityRows c p r ++ placementRows c p r ++ LLrows c p r

end Joint.ModuleSupport
