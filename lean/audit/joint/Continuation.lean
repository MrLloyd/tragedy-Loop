import Protagonist.Protocol
open Joint Lean Rule Machine

namespace Audit.Continue

def input (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{name}.json"))

def check (ok : Bool) (why : String) : Except String Unit := do
  unless ok do throw why

def read (j : Json) : Except String Query := do
  let .accepted q ← intake (Json.mkObj [("audience",.str "joint"),("authorized",.bool true),
    ("views",Key.fld j "views")]) | throw "验收历史未受理"
  return q

def permute (j : Json) : Except String Json := do
  let a::b::c::d::[] := Key.items (Key.fld j "roster") | throw "非四槽"
  let swap := fun r t => (r.setObjVal! "role" (Key.fld t "role")).setObjVal! "sources" (Key.fld t "sources")
  return j.setObjVal! "roster" (toJson [a,swap b c,swap c b,d])

def verify (before after : Json) : Except String Unit := do
  let old ← read before
  let q ← read after
  check (q.extendsOld old) "追加方向"
  let (a,_) ← (← Session.start old 1 []).run 1
  let hit::_ := a.saved | throw "初版未命中"
  check (a.keys == [hit.key]) "首个写法应只产生一键"
  let b ← a.resume (← Session.start q 2 [])
  check (b.saved.isEmpty && b.prior == [hit.writing] && b.keys.isEmpty &&
    b.turn == a.turn && b.table.decks.length == a.table.decks.length) "换版污染或重置"
  let (d,reply) ← b.run 1
  let h::_ := d.saved | throw "同一原串未恢复同键"
  check (h.candidate == hit.candidate && d.keys == a.keys &&
    d.saved.all (fun x => exactView q.target x.state) && d.turn == a.turn &&
    (Key.items (Key.fld reply "results")).length == 1) "新版证人无效或游标变化"
  let (later,empty) ← d.run 1
  check (later.keys == d.keys && later.turn == a.turn + 1 &&
    (Key.items (Key.fld empty "results")).isEmpty) "重复发布或跳过剩余页"
  let (fresh,_) ← (← Session.start q 1 []).run 1
  check (fresh.keys == d.keys) "重开与追加不同"
  -- 此处单独取两个真实分配作封闭域，其他调度、逐页核验和去重使用生产函数。
  let next ← permute h.candidate
  let limited := Family.ofList [hit.candidate,next]
  let (got,_) ← ({b with initial := limited}).run 5
  let start ← Session.start q 1 []
  let (reference,_) ← ({start with initial := limited}).run 5
  check (got.keys == reference.keys && got.keys.length == 2 &&
    got.keys.contains (gameKey next) && !(a.keys.contains (gameKey next))) "漏掉未扫描项"
  -- 正式路径上的一段连续无公告边，余深逐次增加，不能在首个不够长的深度停掉全部页。
  let some root ← begin? q (Key.fld after "config") | throw "正向初见"
  let ls ← after.getObjValAs? (List Json) "labels"
  let mut s := root
  let mut run := 0
  let mut longest := 0
  for l in ls do
    let t ← Protocol.takeStep Round.program s l
    if ["0","1","2"].all (fun seat => visible s seat == visible t seat) then
      run := run + 1
      longest := max longest run
    else run := 0
    s := t
  check (longest ≥ 3 && exactView q.target s) "静默前缀未复现"
  check ((search {} q.target root 4).hit.isNone && (search {} q.target root ls.length).hit.isSome)
    "短深度未命中阻断重新核验"
  let high := 100003
  let rs : Make.Roster := ⟨[("仙人","神社")],Family.ofList [none],Family.ofList [none]⟩
  let atLayer := fun n => Make.extras q.seed rs {y := "FS.R3", x := ["FS.R6"]} n
  let some large := (atLayer high).get high | throw "大限度缺页"
  check ((atLayer 0).size == 1 && ((atLayer (high-1)).get high).isNone &&
    Key.fld large "limit" == toJson high) "限度截断"
  for i in [:16] do
    for j in [:16] do
      check (diagonal (tri (i+j)+j) == ⟨i,j⟩) "对角调度"

end Audit.Continue

def main : IO Unit := do
  IO.ofExcept (Audit.Continue.verify (← Audit.Continue.input "spent") (← Audit.Continue.input "same"))
  IO.println "旧版撤键、同串所有历史续算、未扫描项和从头两键一致。静默重试、X=100003、256 地址通过。"
