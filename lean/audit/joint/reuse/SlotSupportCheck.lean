import Protagonist.SlotSupport

namespace SlotSupportCheck
open Rule Joint Joint.Support Joint.SlotRelation
open Lean (Json)

#print Joint.SlotSupport.Supported
#print Joint.SlotSupport.Permitted
#check @Joint.SlotSupport.raw
#print axioms Joint.SlotSupport.raw
#check @Joint.SlotSupport.allSlots
#print axioms Joint.SlotSupport.allSlots
#check @Joint.SlotSupport.noGains
#print axioms Joint.SlotSupport.noGains
#check @Joint.SlotSupport.dataOf
#print axioms Joint.SlotSupport.dataOf
#check @Joint.SlotSupport.permitsPairs
#print axioms Joint.SlotSupport.permitsPairs
#check @Joint.SlotSupport.paired
#print axioms Joint.SlotSupport.paired
#check @Joint.SlotSupport.criterion
#print axioms Joint.SlotSupport.criterion
#check @Joint.SlotSupport.master_iff
#print axioms Joint.SlotSupport.master_iff
#check @Joint.SlotSupport.original
#print axioms Joint.SlotSupport.original

/-- 只构造函数输入，缺姓名的一侧故意不与制作同史。 -/
def probe (present gain : Bool) : Query :=
  let who := if present then "职员" else "医生"
  let start := ["阶段","=","轮初",";","角色",who,"=","都市","活"]
  let msgs := [("盘面",start),("盘面",["阶段","=","5"])] ++
    if gain then [("盘面",["实物","都市","密","=","1"])] else []
  ⟨"A",⟨"FS",2,1,0,some 1,[],[],[],[]⟩,[⟨"A",msgs,[]⟩],[]⟩

def special (j : Json) : IO Unit := do
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "roster")
  let role := fun n => Json.mkObj [("front",.str n),("back",.null)]
  let cards := (rs.set! 0 (rs[0]!.setObjVal! "role" (role "关键人物"))).set! 3
    (rs[3]!.setObjVal! "role" (role "杀手"))
  let cfg := (((j.setObjVal! "y" (.str "FS.R3")).setObjVal! "x"
    (Lean.toJson ["FS.R6"])).setObjVal! "extra" (Json.mkObj [])).setObjVal! "roster" (.arr cards)
  for present in [false,true] do
    for gain in [false,true] do
      let q := probe present gain
      let (g,xs) ← IO.ofExcept (fromRaw cfg.compress (restrictSlots q))
      let ok := !gain || present
      unless (gainsOf q).isEmpty == !gain && g.exactTest xs == ok &&
          (checked cfg.compress (restrictSlots q)).test do throw (IO.userError "主谋许可")
      if gain then
        unless (inference q).domain.contains (master,"职员") == present do
          throw (IO.userError "主谋原子")
      if !ok then
        let .unknown := checked cfg.compress (restrictSlots q) | throw (IO.userError "缺原子")
  IO.println "主谋原子与增密交叉四例通过"

def run : IO Unit := do
  -- 同一解在两种枚举中可位于不同地址。
  let rows := [[0,1],[0]]
  let wide := Matching.assignments rows [0,1] false
  let small := Matching.assignments rows [0,1] true
  unless wide.get 1 == some [1,0] && small.get 0 == some [1,0] &&
      wide.get 0 == none do throw (IO.userError "地址依赖收缩开关")
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/configs.json") >>= Json.getArr?)
  unless js.size == 9 do throw (IO.userError "配置数")
  for j in js do
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    let w := j.compress
    let r ← IO.ofExcept (Casting.decode j)
    let ps ← IO.ofExcept (Formal.values r)
    let (g,xs) ← IO.ofExcept (fromRaw w allowAll)
    let .fixed _ (some _) := checked w allowAll | throw (IO.userError "全允")
    unless g.exactTest xs && g.possible do throw (IO.userError m)
    let deny : AllowSlot := fun _ _ _ _ _ => false
    let (d,ds) ← IO.ofExcept (fromRaw w deny)
    let .unknown := checked w deny | throw (IO.userError "全拒绝")
    unless !d.exactTest ds && (checked w deny).test do throw (IO.userError "全拒绝许可")
    if m == "FS" then
      let narrow : AllowSlot := fun _ _ a f _ => a != "职员" || f == master
      let (b,ys) ← IO.ofExcept (fromRaw w narrow)
      let ns := b.sorted.map Prod.fst
      unless ns != b.cards && ns.head? == some "职员" && b.exactTest ys &&
          decide ((ns.zip ys).Perm ps) && decide ((filled ys).Perm b.p.slots) do
        throw (IO.userError "换序")
      for shrink in [false,true] do
        let f := Matching.assignments b.graph b.stock shrink
        unless (List.range f.size).any (fun k => f.get k == some ys) do
          throw (IO.userError "地址")
      special j
    IO.println s!"{m} 普通 {ps.length} 全允与全拒绝通过"

#eval run
end SlotSupportCheck
