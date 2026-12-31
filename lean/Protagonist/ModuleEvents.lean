import Protagonist.ModuleFaces

/-! 只以“事件”消息给真实 301 定位。AI 调用没有该消息。日历域按原日键共享，
    分别约束发生与效果。发生前盘不能用 MC 入口的增量。 -/
namespace Joint.ModuleSupport
open Support

structure Item where
  key : String
  actor : String
  deriving DecidableEq, Repr

def Item.crowd (t : Item) := ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains t.key

def Item.names (t : Item) :=
  if t.actor == "临时工" then ["临时工","临时工？"] else [t.actor]

def Item.actual (t : Item) : String :=
  (Rule.Event.catalogue.lookup t.key).map Prod.fst |>.getD ""

def Item.area? (t : Item) : Option String :=
  (Rule.Death.bindings.find? (·.key == t.key)).map Rule.Death.Binding.zone

def items (p : Scope) (d : Nat) (title : String) : List Item :=
  match p.days.bind (·.lookup d) with
  | some (_,_,key,a) => [⟨key,a⟩]
  | none => (Make.events p.m title).flatMap fun key =>
    (if (Item.mk key "").crowd then Make.boards else p.names).map (Item.mk key)

def Section.announced (e : Section) := e.start.msg.2[1]? == some "发生"
def Section.code (e : Section) := e.start.msg.2.head?.getD ""
def Section.tag (e : Section) := "G8/" ++ toString e.start.index
def Section.date (e : Section) := e.start.prior.day

def Panel.crowd (s : Panel) (t : Item) :=
  let n := s.dead.countP (s.zone · == t.actor) + s.count t.actor "密"
  let k := if t.key == "HSA.E7" then 0 else if t.key == "HSA.E9" then 1 else 2
  decide (k ≤ n)

/-- 常量角色的限度取原表达，仙人未定附参保留。 -/
def limits := Rule.Deal.characterNames.filterMap fun a =>
  match Rule.eval [] ⟨[],[],[],[]⟩ [] (Rule.Event.threshold (Rule.Casting.card a)) with
  | .ok (.n n) => some (a,n)
  | _ => none

def Scope.score (p : Scope) (s : Panel) (a title r : String) :=
  if ["阴谋活动","廷达罗斯之嗅","空想事件"].contains title then s.localPlot a
  else if title == "希望之光" || (p.m == "AHR" && s.meter % 2 == 1) then s.friendly a
  else if a == "AI" then s.physical a
  else
    let more := r == "祭品" || (p.plan.y == "MC.R3" && ["连续杀人","自杀"].contains title)
    s.uneasy a + (if more then s.count a "密" - s.count a "希" else 0)

/-- required 为真只取已确定会使其通过的条件，假时取可能通过的条件。
    手下的禁用、侦探选区以及未分配外卡均保留区间。 -/
def Scope.pass (p : Scope) (s : Panel) (t : Item) (a r : String) (required : Bool) : Bool :=
  if !s.live a then false else
  let possible := fun b role => if required then p.certain s b role else p.possible s b role
  let forbidden := fun b => if required then p.possible s b "预言家" else p.certain s b "预言家"
  let region := s.zone a
  let nearby := s.atZone region
  if (required && a == "手下") || nearby.any (fun b => b != a && forbidden b) then false else
  let detect := p.m == "MC" && s.meter == 0 && s.living.any fun b =>
    possible b "侦探" &&
      (if b == "大人物" then
         if required then s.zone b == region && s.territory == some region
         else s.zone b == region || s.territory.isNone || s.territory == some region
       else s.zone b == region)
  let watcher := 0 < s.count a "绝" && nearby.any (possible · "监视者")
  if r == "强迫症" || t.key == "AHR.E6" || detect || watcher then true else
  let title := t.actual
  let scale := if a == "教主" then 2 else 1
  let easier := if ["前兆","送葬","冲动杀人"].contains title then scale else 0
  let prophet := p.plan.x.contains "MZ.R9" && r == "平民" && s.living.any (possible · "预言家")
  let limit := if a == "仙人" then optionNumber p.extras "limit" else limits.lookup a
  match limit with
  | none => !required
  | some n =>
    let need := n + (if title == "猎奇杀人" then scale else 0)
    decide (need ≤ p.score s a title r + easier + (if prophet then 1 else 0))

def entryOK (p : Scope) (e : Section) (t : Item) : Bool :=
  let s := e.start.prior
  if t.crowd then s.crowd t == e.announced else
  let limit := fun a =>
    if e.announced then
      (p.options a).any fun base => p.pass s t a (p.current s a base) false
    else (p.options a).all fun base => p.pass s t a (p.current s a base) true
  t.names.any limit == e.announced

/-- 这里只反查真实事件阶段内已经到达的主死。WM 的事件尾另有追猎日。
    仙人、双胞胎的虚位影响区域死者集合，不改 LL 的在区修正。
    教主可以再次结算。同批盘差又可能先于主死，故允许同段内不晚于主死的左盘。 -/
def heroSource (p : Scope) (e : Section) (t : Item) : Bool :=
  if !(e.has "主人公死亡") || p.m == "WM" then true
  else if !e.announced || t.actor == "黑猫" then false
  else match t.area? with
  | some z => e.body.all fun m =>
      m.kind != "主人公死亡" || e.body.any fun row =>
        row.index ≤ m.index && 2 ≤ row.prior.areaPlot p.plan.y z
  | none => ["MZ.E3","HSA.E5","AHR.E3","AHR.E4","LL.E11"].contains t.key

/-- 一个“事件”只限定一次真实入口。未到 311 的公告不给出死亡或耗护的负证。 -/
def opening (p : Scope) (e : Section) (t : Item) : Bool :=
  let s := e.start.prior
  let whereTo := e.exit.map (·.post.phase)
  let spent := e.body.any fun r => r.spent || r.hasDeath
  let blocked := e.body.filter (·.kind == "封锁")
  let attached := e.body.filter fun r => r.post.attached != r.prior.attached
  let moved := e.body.any fun r => r.post.places.any fun (a,z) => r.prior.zone a != z
  let firstGain := if t.actor == "黑猫" then 1 else if t.key == "MC.E8" then 2
    else if t.key == "MC.E11" then 0 else 1
  let intro := if p.m == "MC" && e.announced then
      match e.body.head? with
      | some r => r.post.meter == s.meter + firstGain
      | none => e.exit.isNone || firstGain == 0
    else true
  let effect := if !e.announced then true
    else if t.actor == "黑猫" then
      !spent && !moved && attached.isEmpty && blocked.isEmpty && !(e.has "揭示")
    else if t.key == "MZ.E3" then
      !spent && !moved && attached.isEmpty && !(e.has "揭示") &&
        !(e.body.any fun r => r.post.counters != r.prior.counters)
    else if t.key == "MC.E11" then whereTo.all (· == "轮末")
    else if t.key == "MC.E6" then
      blocked.all fun r => r.msg.2.any fun z => t.names.any fun a =>
        a == "仙人" || p.possible s a "双胞胎" || s.zone a == z
    else if t.key == "HSA.E9" then attached.all fun r =>
      (r.post.attached.lookup t.actor).getD 0 > (r.prior.attached.lookup t.actor).getD 0
    else if ["MZ.E2","MC.E2","HSA.E8"].contains t.key then attached.all fun r =>
      t.names.any fun a => (r.post.attached.lookup a).getD 0 > (r.prior.attached.lookup a).getD 0
    else if ["LL.E8","MZ.E9"].contains t.key then
      (e.body.filter (·.kind == "揭示")).all fun r => r.msg.2.head?.any t.names.contains
    else if t.area?.isSome then
      e.body.all fun row => !(row.spent || row.hasDeath) ||
        1 ≤ row.prior.areaPlot p.plan.y (t.area?.getD "")
    else true
  entryOK p e t && intro && effect && heroSource p e t

def dayAxis (d : Nat) (ts : List Item) : Axis := ("预定/" ++ toString d,numbers ts.length)
def readItem (ts : List Item) (i : String) : Option Item := do
  let k ← i.toNat?
  ts[k]?

def actorRows (p : Scope) (e : Section) (ts : List Item) : List Factor :=
  let d := dayAxis e.date ts
  let first := Factor.unary (e.tag ++ "/公告") d fun i => (readItem ts i).any (opening p e)
  let s := e.start.prior
  let actors := ((ts.filter (!·.crowd)).flatMap Item.names).eraseDups
  let active := actors.filter fun a => s.live a && (p.options a).any fun x =>
    ts.any fun t => t.names.contains a &&
      p.pass s t a (p.current s a x) (!e.announced) != e.announced
  first :: active.map fun a =>
    pairRow (e.tag ++ "/通过/" ++ a) d (p.axis a) fun i j =>
      (readItem ts i).any fun t =>
        t.crowd || !t.names.contains a || (e.announced && t.names.length > 1) ||
          (p.read a j).any (fun base =>
            p.pass s t a (p.current s a base) (!e.announced) == e.announced)

/-- G3.护卫作用于一个目标的总请求。替死只能接收扣护后的余量。 -/
def mitigated (immune : Bool) (guards requests : Nat) : Nat × Nat :=
  let n := if immune then 0 else requests
  let debit := guards - (guards - n)
  (debit,n-debit)

def debitMatches (r : Read) (a : String) (immune : Bool) (n : Nat) : Bool :=
  let g := r.prior.count a "护"
  let (debit,damage) := mitigated immune g n
  let canSubstitute := a != "从者" && r.prior.live "从者" && r.prior.zone a == r.prior.zone "从者"
  let transfer := a == "从者"
  let died := r.post.dead.contains a
  if transfer then !immune || (!died && r.post.count a "护" == g)
  else r.post.count a "护" == g - debit &&
    if died then 0 < damage else damage == 0 || canSubstitute

def areaRead (p : Scope) (r : Read) (t : Item) (a role : String) :=
  match t.area? with
  | none => true
  | some z =>
    let virtual := t.names.contains a && (a == "仙人" || role == "双胞胎")
    let immune := p.immune r.prior a role
    let atZone := r.prior.zone a == z
    let one := debitMatches r a immune 1
    let many := t.actor == "临时工" && debitMatches r a immune 2
    ((atZone || virtual) && (one || many)) || ((!atZone || virtual) && debitMatches r a immune 0)

def deathKey (p : Scope) (s : Panel) (role : String) : Bool :=
  role == "关键人物" || (role == "不安定因子" && 2 ≤ s.areaPlot p.plan.y "都市") ||
    (role == "偏执狂" && p.plan.x.contains "WM.R10")

def deathRows (p : Scope) (e : Section) (ts : List Item) (r : Read) : List Factor :=
  let s := r.prior
  let d := dayAxis e.date ts
  let whereAt := e.tag ++ "/311/" ++ toString r.index
  let zoneChecks := if ts.any (·.area?.isSome) then
      s.living.map fun a =>
        pairRow (whereAt ++ "/" ++ a) d (p.axis a) fun i j =>
          (readItem ts i).any fun t => (p.read a j).any fun slot =>
            areaRead p r t a (p.current s a slot)
    else []
  let affected := s.living.filter fun a =>
    r.post.dead.contains a || r.post.count a "护" < s.count a "护"
  zoneChecks ++ affected.map fun a =>
    (p.atRole s a (!p.immune s a ·)).require (whereAt ++ "/实际伤害/" ++ a)

/-- MC 的真实事件段、死亡批和死时均无实不安扣减。317 只扣当事愚者，
    即使当事人已经死亡也可触发。中断的余段不能凭未清不安反推身份。 -/
def foolRows (p : Scope) (e : Section) (ts : List Item) : List Factor :=
  if p.m != "MC" then [] else
  let d := dayAxis e.date ts
  e.body.flatMap fun r =>
    let cleared := r.prior.counters.filterMap fun ((a,k),n) =>
      if k == "不安" && r.post.count a k < n then some a else none
    cleared.map fun a =>
      pairRow (e.tag ++ "/317/" ++ a) d (p.axis a) fun i j =>
        (readItem ts i).any fun t =>
          e.announced && t.names.contains a && r.post.count a "不安" == 0 &&
          (p.read a j).any fun slot => p.current r.prior a slot == "愚者"

def eventRows (p : Scope) (e : Section) : List Factor :=
  let ts := items p e.date e.code
  let batches := e.body.filter fun r => r.hasDeath || r.spent
  let actual := batches.flatMap fun r =>
    (r.post.dead.filter (!r.prior.dead.contains ·)).map fun a =>
      p.atRole r.prior a (deathKey p r.prior)
  let failures := if e.has "失败" then someRows (e.tag ++ "/312/死时") actual
    else if e.exit.isSome && !(e.has "主人公死亡") then
      actual.map fun t => Factor.unary (e.tag ++ "/312/无失败") t.axis (!t.holds ·)
    else []
  actorRows p e ts ++ batches.flatMap (deathRows p e ts) ++ failures ++ foolRows p e ts

end Joint.ModuleSupport
