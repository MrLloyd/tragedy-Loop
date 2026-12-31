import Protagonist.Protocol

/-! 实际 request 入口与有界原始历史的差分。协议不接收写法或历史。
    仅在独立验收进程中固定原始写法，另验每次完整轮的停点和未访行。 -/
namespace Audit.Bounded
open Lean Rule Machine Joint

def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def echo (x : String) : IO Unit := do
  IO.println x
  (← IO.getStdout).flush

def read (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def atKey (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def arrayList (j : Json) := (j.getArr?.toOption.getD #[]).toList
def seats (a : String) : List String := if a == "joint" then ["0","1","2"] else [a]

def init (c : Json) := IO.ofExcept (Flow.beginGame Round.program Round.extra c)

def walk (s : State) (d : Nat) : IO State := do
  let mut u := s
  for _ in [:d] do
    let some n ← IO.ofExcept (normalize Round.program u) | throw (IO.userError "缺点")
    let [l] := n.page 0 1 | throw (IO.userError "无标签")
    u ← IO.ofExcept (step Round.program u l)
  return u

def wire (c : Json) (s : State) (a : String) (version := 0) : IO Json := do
  let j ← IO.ofExcept (Rule.Protocol.groupedView Round.program s c a (a == "joint") s.log.length)
  let vs := ((seats a).zip (arrayList (atKey j "views"))).map fun (i,v) => v.setObjVal! "seat" (.str i)
  let q := Json.mkObj [("audience",.str a),("authorized",toJson (a == "joint")),
    ("views",toJson vs),("choiceGroups",atKey j "choiceGroups"),("work",toJson 1)]
  return if version == 0 then q.setObjVal! "op" (.str "open")
    else (q.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson version)

def submit (old : Memory) (line : Json) (status := "partial") : IO (Session × Json) := do
  let (mem,rep) := request old line.compress
  check (atKey rep "status" == .str status) s!"应答应为 {status}，实得 {rep.compress}"
  let some s := mem | throw (IO.userError "缺会话")
  return (s,rep)

/-- 独立按游戏键字段表编排。此处不调用被测端的 Key、gameKey 或 eraseText。 -/
def encode (ss : List String) := ss.foldr (fun v w => s!"{v.toList.length}:{v}" ++ w) ""
def part : Json → String
  | .num n => "n" ++ toString n
  | .str s => "s" ++ s
  | _ => "_"
def parts (j : Json) (names : List String) := encode (names.map (part ∘ atKey j))

def refKey (c : Json) : String :=
  let kids := fun j n => arrayList (atKey j n)
  let day := fun j => parts j ["day","title","note","event","actor"]
  let bags := (kids c "roster").map fun p =>
    let sources := (kids p "sources").map fun x => encode ((arrayList x).map part)
    (parts p ["name","origin"],parts (atKey p "role") ["front","back"],encode sources.mergeSort)
  let cards := bags.map fun (id,f,b) =>
    let bs := bags.filterMap fun (_,face,bag) => if face == f && bag != "" then some bag else none
    encode [id,f,if bs.eraseDups.length ≥ 2 then b else ""]
  encode [parts c ["m","seats","talk","special","loops","days","d","y"],
    encode ((kids c "x").map part), parts (atKey c "extra")
      ["b","t","added","copy","territory","limit","loop","day","y2"],
    encode ((kids c "calendar").map day).mergeSort, encode cards.mergeSort]

/-- 盘面逐行、手牌逐对，仅在协议许可的无序块内排序。 -/
def packet (x : Msg) : String × List String :=
  let (tag,args) := x
  (tag, match tag with
    | "盘面" =>
      let rs := args.splitBy fun v _ => v != ";"
      (rs.map fun row =>
        encode (if row.head? == some "标志" then row.take 3 ++ (row.drop 3).mergeSort else row)).mergeSort
    | "手牌" => ((List.range (args.length / 2)).map fun i => encode ((args.drop (2*i)).take 2)).mergeSort
    | "同身份" | "终局" => args.mergeSort
    | _ => args)

structure Goal where
  columns : List (String × List Msg)
  groups : List (List Nat)

/-- 比对初见和授权，不以搜索得到的 Query 为基准。 -/
def expect (line c : Json) (root : State) : IO Goal := do
  let a ← IO.ofExcept (line.getObjValAs? String "audience")
  let views := arrayList (atKey line "views")
  check (views.length == (seats a).length) "列数"
  let mut cols := []
  for (i,v) in (seats a).zip views do
    let hdr ← IO.ofExcept (Rule.Protocol.first Round.program root c i)
    check (hdr.compress == (atKey v "initial").compress && atKey v "seat" == .str i) "初见或授权不符"
    let msgs ← IO.ofExcept (v.getObjValAs? (List Msg) "messages")
    cols := cols ++ [(i,msgs.map packet)]
  return ⟨cols,← IO.ofExcept (line.getObjValAs? (List (List Nat)) "choiceGroups")⟩

def observeRaw (g : Goal) (s : State) : Goal :=
  let seats := g.columns.map Prod.fst
  let cols := seats.map fun i => (i, ((observe s i s.log.length).getD []).map packet)
  let rows := s.log.map fun e => seats.map fun i =>
    (e.messages.filter fun m => m.kind == "选择" && m.audience.contains i).length
  ⟨cols,rows.filter (fun row => row.sum > 0)⟩

def starts [BEq α] (xs ys : List α) := ys.take xs.length == xs

def compatible (g : Goal) (s : State) : Bool :=
  let raw := observeRaw g s
  starts raw.groups g.groups &&
    (raw.columns.zip g.columns).all fun (u,v) => u.1 == v.1 && starts u.2 v.2

def complete (g : Goal) (s : State) : Bool :=
  let raw := observeRaw g s
  raw.groups == g.groups && raw.columns == g.columns

/-- 按原始 enabled/step 分层穷举，保留零步、中间层、所有不相容支及完整状态。
    同一标签重复出现时仍只构成一条有此标签的边。 -/
structure Raw where
  root : State
  limit : Nat
  states : List State

def exhaust (s : State) (depth : Nat) : IO Raw := do
  let mut level := [s]
  let mut states := [s]
  for _ in [:depth] do
    let mut next := []
    for u in level do
      let ls ← IO.ofExcept (enabled Round.program u)
      for l in ls.eraseDups do
        let v ← IO.ofExcept (step Round.program u l)
        next := v :: next
    level := next.reverse
    states := states ++ level
  return ⟨s,s.log.length + depth,states⟩

def path (s : State) := s.log.map Event.label

def diff [BEq α] (why : String) (want got : List α) : IO Unit := do
  let lost := want.filter (!got.contains ·)
  let extra := got.filter (!want.contains ·)
  check (lost.isEmpty && extra.isEmpty) s!"{why} 漏 {lost.length} 多 {extra.length}"

def children (ss : List State) (p : State) :=
  ss.filter fun t => t.log.length == p.log.length + 1 && starts p.log t.log

def incoming (xs : List State) := xs.filterMap fun t => t.log.getLast?.map Event.label

structure Expected where
  matched : List State
  stops : List State

def evaluate (r : Raw) (line c : Json) : IO Expected := do
  let g ← expect line c r.root
  let matched := r.states.filter (compatible g)
  return ⟨matched,matched.filter (complete g)⟩

/-- 先由原始树中实际保留下来的子状态反推出已访边，再核验保存的正规形、
    已访表及其对原域的补集。无叶时全部原始边须已有相应后盘。 -/
def pending (name : String) (r : Raw) (deck : Frontier.Deck) (ss : List State) : IO Nat := do
  let mut total := 0
  for p in ss do
    if p.log.length < r.limit then
      let why := s!"{name} 父长{p.log.length}"
      let raw := children r.states p
      let done := children ss p
      let left := raw.filter (!done.contains ·)
      let leaves := deck.todo.filter fun x => x.state == p
      let mut todo := []
      match leaves with
      | [] => check left.isEmpty s!"{why} 父已结清仍有未访"
      | [x] =>
        let n ← IO.ofExcept (normalize Round.program p)
        let (ls,seen) ← match x.rest with
          | none => pure ((n.map Normal.labels).getD [],[])
          | some (cached,seen) => do
            check (some cached == n) s!"{why} 保存正规形不符"
            pure (cached.labels,seen)
        check (seen.eraseDups == seen) s!"{why} 重复执行"
        diff (why ++ " 已访") (incoming done) seen
        diff (why ++ " 原域") (incoming raw) ls
        todo := ls.filter (!seen.contains ·)
      | _ => throw (IO.userError s!"{why} 父叶多份")
      diff (why ++ " 未访") (incoming left) todo
      total := total + todo.eraseDups.length
  return total

/-- 此处有限窗在首个大放置域之前，或仅含指定放置者的一步。
    快速轮只取到第一整步命中。完整轮逐层复核，包括命中后的静默尾。 -/
def inspect (name w : String) (r : Raw) (g : Expected) (s : Session) (top : Nat)
    (reply : Option Json := none) (onlyNew := false) : IO (Nat × Nat × Nat) := do
  let some deck := s.table.decks.lookup w | throw (IO.userError s!"{name} 缺少原写法")
  let c ← IO.ofExcept (Json.parse w)
  let wanted := g.matched.filter fun u => u.log.length ≤ top
  let stops := g.stops.filter fun u => u.log.length ≤ top
  let got := deck.ordered
  check (!deck.failed && got.eraseDups == got) s!"{name} 重复或失败"
  diff (name ++ " 原写法历史") (wanted.map path) (got.map path)
  diff (name ++ " 逐历史完整后盘") wanted got
  let todo ← pending name r deck got
  let hits := s.saved.filter fun x => x.writing == w
  check (hits.all fun x => x.candidate.compress == c.compress) s!"{name} 候选原串错配"
  diff (name ++ " 停点") stops (hits.map Hit.state)
  diff (name ++ " 停点长度") (stops.map (·.log.length)) (hits.map (·.state.log.length))
  let keys := (stops.map fun _ => refKey c).eraseDups
  diff (name ++ " 键") keys (hits.map Hit.key)
  if let some rep := reply then
    let rs := arrayList (atKey rep "results")
    let expected := if onlyNew then [] else keys
    diff (name ++ " 发布键") (expected.map Json.str) (rs.map (atKey · "key"))
    check (rs.length == expected.length && atKey rep "complete" == .bool false &&
      rs.all (fun x => atKey x "key" == .str (refKey (atKey x "candidate"))))
      s!"{name} 重复发布或键与候选不符"
  return (got.length,stops.length,todo)

def more (v : Nat) := Json.mkObj [("op",.str "more"),("version",toJson v),("work",toJson 1)]

def openFirst (line : Json) : IO (Session × Json) := do
  let mut (s,r) ← submit none line
  for _ in [:100] do
    if !s.table.decks.isEmpty then break
    check (s.saved.isEmpty && atKey r "results" == .arr #[]) "未建树先发结果"
    (s,r) ← submit (some s) (more s.version)
  check (s.table.decks.length == 1) "预算内未找到首份正式原写法"
  return (s,r)

def full (s : Session) (w : String) (depth : Nat) : IO Session :=
  IO.ofExcept (s.visit ⟨w,false,depth,Session.originalAddress 2⟩)

/-- 同一解码的两串分别保留原史。复核两串须用两票，第二票同键不重发。 -/
def pair (tag w : String) (r : Raw) (g f : Expected) (s : Session) (ext : Json) : IO Unit := do
  let v := " \t" ++ w ++ "\n"
  check (v != w && (Json.parse v).toOption == (Json.parse w).toOption) s!"{tag} 同物异串"
  let old ← full s v r.limit
  let _ ← inspect (tag ++ " 异写未追加") v r g old r.limit
  let (first,r1) ← submit (some old) ext
  check (first.prior == [w] && first.keys.length == 1) s!"{tag} 旧串按键合并"
  let _ ← inspect (tag ++ " 先复异写") v r f first r.limit (some r1)
  let (second,r2) ← submit (some first) (more 2)
  check (second.prior.isEmpty && second.keys.length == 1 &&
    second.table.decks.length == 2) s!"{tag} 二次复核按键丢写法"
  let _ ← inspect (tag ++ " 复验原串") w r f second r.limit (some r2) true
  let _ ← inspect (tag ++ " 异写仍在") v r f second r.limit
  return ()

/-- 比较拒收前后的相同票位、保存历史和未决行。 -/
def unchanged (s t : Session) : Bool :=
  let cut := fun x : Session => x.table.decks.map fun (w,d) =>
    (w,d.settled,d.failed,d.todo.map fun (u : Frontier.Leaf) => (u.state,u.rest,u.tried,u.parked))
  let control := fun x : Session =>
    (x.version,x.turn,x.since,x.prior,x.table.consumed,x.plan.q,x.recorded,x.anchors,x.routes,
      x.table.entries.length,x.table.trial.newest.length,x.table.deferred.length,
      x.recovery.map fun p => (p.origin.version,p.turn))
  let hits := fun x : Session => x.saved.map fun h => (h.writing,h.candidate.compress,h.state)
  control s == control t && cut s == cut t && hits s == hits t

def refused (s : Session) (ext : Json) : IO Session := do
  let changed := (arrayList (atKey ext "views")).map fun v =>
    let ms := arrayList (atKey v "messages")
    v.setObjVal! "messages" (toJson (ms.drop 1))
  let mut old := s
  for j in [ext.setObjVal! "version" (toJson 0),ext.setObjVal! "views" (toJson changed),
            ext.setObjVal! "choiceGroups" (toJson [[0,0,0]])] do
    let (t,r) ← submit (some old) j "invalid"
    check (unchanged s t && atKey r "results" == .arr #[]) "追加拒收破坏会话"
    old := t
  return old

def play (s : State) (xs : List Json) : IO State :=
  xs.foldlM (fun u x => IO.ofExcept (Rule.Protocol.takeStep Round.program u x)) s

def truncate (j : Json) (owner : String) : IO Json := do
  let mut vs := []
  for v in arrayList (atKey j "views") do
    let mut view := v
    if atKey v "seat" == .str owner then
      let msgs ← IO.ofExcept (v.getObjValAs? (List Msg) "messages")
      check (msgs.getLast?.map Prod.fst == some "暗置" &&
        msgs.dropLast.getLast?.map Prod.fst == some "盘面") s!"未跨同一盘面和暗置 {msgs.map Prod.fst}"
      view := v.setObjVal! "messages" (toJson msgs.dropLast)
    vs := vs ++ [view]
  return j.setObjVal! "views" (toJson vs)

/-- 仅将前沿固定在原始重放已经到达的父历史。先在完整票上触发行保留，
    追加时走真实协议并重新依据新目标选行，无须把手牌或标签交给协议。 -/
def placement : IO Unit := do
  let fixture ← read "audit/joint/fixtures/same.json"
  let c := atKey fixture "config"
  let w := c.compress
  let xs := arrayList (atKey fixture "labels")
  let mut s ← play (← init c) (xs.take 13)
  for (i,owner) in (["0","1","2"].zipIdx.map Prod.swap) do
    let t ← play s ((xs.drop (13+i)).take 1)
    let r ← exhaust s 1
    check (r.states.contains t && r.states.length > 2) "原始放置样本"
    for a in [owner,"joint",toString ((i+1)%3)] do
      let knows := a == owner || a == "joint"
      let j ← wire c t a
      let old ← if knows then truncate j owner else wire c s a
      let ext ← wire c t a 1
      let .accepted q ← IO.ofExcept (intake old) | throw (IO.userError "旧目标未受理")
      let base ← IO.ofExcept (installGrant old (← IO.ofExcept (Session.start q 1 [])))
      let localDeck := {base with table := {base.table with decks := [(w,.seed s)]}}
      let x ← full localDeck w 1
      let desc := s!"FS {t.log.length}步/{a}"
      let before ← inspect (desc ++ " 切点") w r (← evaluate r old c) x r.limit
      let (y,ry) ← submit (some x) ext
      let after ← inspect (desc ++ " 补足") w r (← evaluate r ext c) y r.limit (some ry)
      let n := r.states.length - 1
      echo s!"{desc} 原域{n} 旧{repr before} 新{repr after} 键{y.keys.length}"
      if knows then
        check (before == (1,0,n) && after == (2,1,n-1) && y.saved.any (·.state == t))
          s!"{desc} 越界或漏补"
      else
        let dest := fun u : State => u.log.getLast?.bind (·.label.values.getLast?)
        let same := r.states.filter fun u => u != s && dest u == dest t
        let k := same.length
        diff (desc ++ " 同目标异牌") same (y.saved.map Hit.state)
        check (before == (1,1,n) && k > 1 && k < n && after == (k+1,k,n-k) && y.keys.length == 1)
          s!"{desc} 其他席仍须按公开目标筛选并保留同目标的所有暗牌"
    s := t

def run (args : List String) : IO Unit := do
  if args.isEmpty || args.contains "placement" then placement
  let cs := arrayList (← read "tests/configs.json")
  let names := ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"]
  diff "配置" (names.map Json.str) (cs.map (atKey · "m"))
  for c in cs do
    let m ← IO.ofExcept (c.getObjValAs? String "m")
    if args.isEmpty || args.contains m then
      let d := if m == "LL" then 5 else 4
      let h ← walk (← init c) d
      let t ← walk h 5
      let mut cache : List (String × Raw) := []
      for a in ["0","1","2","joint"] do
        let line ← wire c h a
        let ext ← wire c t a 1
        let (x,rx) ← openFirst line
        let [(w,_)] := x.table.decks | throw (IO.userError "非单写法")
        let j ← IO.ofExcept (Json.parse w)
        let r ← match cache.lookup w with
          | some tree => pure tree
          | none => exhaust (← init j) (d+5)
        cache := (w,r) :: cache
        let g ← evaluate r line j
        let f ← evaluate r ext j
        let tag := m ++ "/" ++ a
        let start ← inspect (tag ++ " 首票") w r g x d (some rx)
        let mut s := x
        let mut cuts := [start]
        for i in [1:6] do
          s ← full s w 1
          cuts := cuts ++ [← inspect s!"{tag} 完整步{i}" w r g s (d+i)]
        if x.turn == 1 then
          let (repeatPage,rp) ← submit (some x) (more 1)
          let _ ← inspect (tag ++ " 重复票") w r g repeatPage d (some rp) true
        let (y,ry) ← submit (some (← refused x ext)) ext
        let fresh ← inspect (tag ++ " 直接追加") w r f y r.limit (some ry)
        let (z,rz) ← submit (some (← refused s ext)) ext
        let resumed ← inspect (tag ++ " 从暂缓处追加") w r f z r.limit (some rz)
        check (fresh == resumed) s!"{tag} 续行差异"
        pair tag w r g f s ext
        echo s!"{tag} 首票{x.turn} 原前缀{r.states.length} 逐层{repr cuts} 追加{repr fresh} 两串同键"

end Audit.Bounded

def main (args : List String) : IO Unit := Audit.Bounded.run args
