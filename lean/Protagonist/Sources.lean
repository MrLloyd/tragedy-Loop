import Rules.Round

/-! 从实际节点及库的可见后缀建立读写索引。只用来确定反查顺序。 -/
namespace Joint.Sources
open Rule Rule.Machine

structure Use where
  read : List String := []
  roots : List String := []
  unknown : Bool := false
  deriving Repr, Lean.ToJson, Inhabited

def Use.union (a b : Use) : Use :=
  ⟨a.read ++ b.read, a.roots ++ b.roots, a.unknown || b.unknown⟩

def Use.unique (a : Use) : Use :=
  ⟨a.read.eraseDups, a.roots.eraseDups, a.unknown⟩

def address : Rule.View → String → String
  | .now,k => "今/" ++ k
  | .past,k => "史/" ++ k
  | .frozen,k => "冻/" ++ k

def direct : E → Use
  | .lit _ | .var _ => {}
  | .field w k => { read := [address w k] }
  | .un _ x => direct x
  | .bin _ x y | .bind _ x y => (direct x).union (direct y)
  | .cond x y z | .fold _ _ x y z => (direct x).union ((direct y).union (direct z))
  | .call k x => (direct x).union { roots := [k] }

abbrev Book := List (String × Use)

def close (lib : Book) (es : List E) : Use :=
  let raw := (es.foldl (fun a e => a.union (direct e)) ({} : Use)).unique
  (raw.roots.foldl (fun a k =>
    a.union ((lib.lookup k).getD {unknown := true})) raw).unique

/-- eval 对一次 call 只开放 definition 后面那段库。 -/
def compile (lib : Library) : Book :=
  lib.foldr (fun d tail => (d.key,close tail [d.body])::tail) []

def domain : Offer → List E
  | .auto => []
  | .select who rows => [who,rows]
  | .draw rows => [rows]
  | .matchRows who n xs ys => [who,n,xs,ys]
  | .words who n xs => [who,n,xs]

def destination : Exit → List String
  | .push (.unit f) => [f.address]
  | .endGame _ => []
  | _ => ["*"]

def output : Exit → List E
  | .ret x | .endGame x => [x]
  | _ => []

structure Entry where
  key : String
  point : Nat
  offer : Use
  action : Use
  publish : Use
  writes : List String
  next : List String
  deriving Repr, Lean.ToJson, Inhabited

def entry (lib : Book) (common : Use) (n : Node) : Entry :=
  let w := n.effect.pre ++ n.effect.patch
  let arcs := n.effect.exits
  let a := close lib ((w.map Prod.snd) ++ arcs.flatMap (fun (g,e) => g :: output e))
  let o := close lib (n.guard :: n.talk :: domain n.offer)
  let p := ((close lib [n.effect.messages]).union common).unique
  ⟨n.key,n.point,o,a,p,(w.map Prod.fst).eraseDups,
   (arcs.flatMap (destination ·.2)).eraseDups⟩

def index (p : Program) : List Entry :=
  let lib := compile p.library
  let common := close lib [p.publish]
  p.nodes.map (entry lib common)

def Entry.unknown (u : Entry) : Bool :=
  u.offer.unknown || u.action.unknown || u.publish.unknown || u.next.contains "*"

def Entry.reads (u : Entry) : List String :=
  (u.offer.read ++ u.action.read ++ u.publish.read).eraseDups

def Entry.affects (u : Entry) (key : String) : Bool :=
  u.unknown || u.writes.contains key

/-- 原始记录每步追加整行，写后可通过当前、冻结以及后继历史读取。 -/
def Entry.feeds (u v : Entry) : Bool :=
  u.unknown || v.unknown || u.next.contains v.key ||
    u.writes.any fun k => [Rule.View.now,.frozen,.past].any fun w =>
      v.reads.contains (address w k)

def backward (rows : List Entry) (start : List String) : Nat → List String
  | 0 => start
  | fuel+1 =>
    let dest := rows.filter fun e => start.contains e.key
    let reads := (dest.flatMap Entry.reads).eraseDups
    let anyUnknown := dest.any Entry.unknown
    let prior := rows.filter fun e =>
      !start.contains e.key && (anyUnknown || e.unknown || e.next.any start.contains ||
        e.writes.any fun k => [Rule.View.now,.frozen,.past].any fun w =>
          reads.contains (address w k))
    if prior.isEmpty then start
    else backward rows ((prior.map Entry.key).eraseDups ++ start) fuel

def origins (rows : List Entry) (field : String) : List String :=
  backward rows ((rows.filter (·.affects field)).map Entry.key).eraseDups rows.length

/-- 根据当前投影要求定位可能来源。只要来源有指向任意一步的续点就保留；
未覆盖的字段、静默分支与间接来源不作删除。 -/
def desired (tokens : List String) : String :=
  if tokens.contains "实物" then "tokens"
  else if tokens.contains "角色" then
    if tokens.contains "死" then "dead" else "loc"
  else if tokens.contains "主人公死亡" || tokens.contains "失败" then "demands"
  else if tokens.contains "槽" then "meter"
  else if tokens.contains "附着" then "attached"
  else if tokens.contains "阶段" then "phase"
  else ""


/-- 在原始声明域上反查谁可能把请求写到该字段。检查本节点及下一批提交。
过此范围的间接变化由完整域保留，绝不以这一命中测试删边。 -/
def table := index Round.program

def near (n : Node) (key : String) : Bool :=
  let candidates := table.filter fun row => row.point == n.point && row.key == n.key
  candidates.any fun row => row.affects key ||
    table.any (fun child => row.next.contains child.key && child.affects key)

def instanceMatch (field : String) (tokens : List String) (l : Label) : Bool :=
  l.values.any fun
    | .pair (.key _ kind) (.many _ _ args) =>
      let texts := args.filterMap fun
        | .key _ k => some k
        | _ => none
      match field,kind,texts with
      | "phase","结束",_ => true
      | _,"友好",a::_ => tokens.contains "友好声明" && tokens.contains a
      | "tokens","能力",_::k::_::target::_ =>
        tokens.contains k && tokens.contains target
      | "dead","能力",_::"杀害"::_::target::_ => tokens.contains target
      | "loc","能力",_::"移动"::_::target::_ => tokens.contains target
      | "demands","能力",_::k::_ => ["主死","全死","失败"].contains k
      | _,_,_ => texts.any fun k => ![";",""].contains k && tokens.contains k
    | _ => false

def targetSources (n : Node) (tokens : List String) : Label → Bool :=
  let key := desired tokens
  if key.isEmpty || near n key then instanceMatch key tokens
  else fun _ => false

end Joint.Sources
