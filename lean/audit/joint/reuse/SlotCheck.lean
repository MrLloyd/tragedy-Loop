import Protagonist.SlotRelation

namespace SlotCheck
open Joint Joint.Support Joint.SlotRelation

def mk (ns : List String) (ss : List Slot) (allow := allowAll) : Input :=
  ⟨⟨ns.map (·,""),Family.ofList [none],Family.ofList [none]⟩,
   {y := "甲",x := ["乙"],slots := ss},allow⟩

def a : Slot := ⟨"甲",none,[("源",1)]⟩
def b : Slot := ⟨"甲",some "里",[("源",1)]⟩
def c : Slot := ⟨"甲",some "异",[("源",1)]⟩
def wrong := {a with sources := [("别",1)]}
def pair := mk ["甲","乙"] [a,a]
def allow : AllowSlot := fun y x n f back =>
  y == "甲" && x == ["乙"] && f == "甲" && (n == "甲" || back == some "里")
def ordered := mk ["甲","乙"] [a,b] allow

#guard pair.exactTest [a,a]
#guard !pair.exactTest [a]
#guard !pair.exactTest [a,wrong]
#guard !pair.exactTest [a,a,a]
#guard !(mk ["甲"] [a,a]).possible
#guard !(mk ["甲"] [b]).exactTest [c]
#guard (mk ["甲"] [{civilian with back := some "里"}]).stock.length == 1
#guard (mk [] []).exactTest []
#guard (mk ["局外人","临时工","模仿犯"] []).stock == [civilian]
#guard (mk ["甲","乙"] [a]).exactTest [civilian,a]
#guard (Choice.fixed (mk ["临时工？"] [a,a]) (some [])).test
#guard ordered.sorted.map Prod.fst == ["乙","甲"]
#guard ordered.exactTest [b,a]
#guard !ordered.exactTest [a,b]
#guard (mk ["甲","乙"] [a,b]).exactTest [a,b]
#guard !(mk ["甲","乙","丙"] [a,a,b] allow).possible
#guard (mk ["甲","乙","丙"] [a,a,b]).possible

def verify (ps : List Path) (ys : List Bool) : IO Unit := do
  let dict := [("组",["同时","先后","反序"]),("自由",["左","右"])]
  let some block := prepare 3 ps dict | throw (IO.userError "字典")
  unless (prepare 3 ps (dict ++ dict)).isNone && (prepare 3 ps [("空",[])]).isNone do
    throw (IO.userError "坏字典")
  let (d,rs) := generate block 3
  let out := (resume rs (pump rs d rs 1) (budget rs d)).branch.domain
  let scan := RowScan.start d (relation block) []
  unless out == result block && (scan.advance 7).finish.domain == scan.finish.domain &&
      (relation block).rows.length == (ys.filter id).length * 6 do throw (IO.userError "恢复")
  for (y,i) in ys.zipIdx do
    unless out.contains (tag block i) == y do throw (IO.userError s!"位置 {i}")
    for e in ObservationLayer.product dict do
      unless (row block i e).all out.contains == y do throw (IO.userError "旁路")
      for k in indices block do
        unless ((part block i k).2 == "⊥") == (k != i) do throw (IO.userError "门位")

def sample : IO Unit := do
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "tests/configs.json") >>= Lean.Json.getArr?)
  let mut seen := []
  for j in data do
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    let raw := " " ++ j.compress ++ " "
    let (g,xs) ← IO.ofExcept (fromRaw raw allowAll)
    unless g.possible && g.exactTest xs && filled g.p.slots == g.p.slots &&
        decide ((filled xs).Perm g.p.slots) && xs.length == g.cards.length do
      throw (IO.userError (m ++ " 袋或允许"))
    let fam := Make.roles g.roster g.p allowAll true (fun _ => Family.ofList [()])
    unless fam.size > 0 && (fam.get 0).isSome do throw (IO.userError "实际制作入口")
    let good : Path := ⟨"F",[1],raw,.fixed g (some xs)⟩
    let bad := {good with choice := .fixed g (some [])}
    let u := {bad with source := "U"}
    let unknown := {good with choice := .unknown}
    let partialPath := {good with choice := .fixed g none}
    verify [bad,good,u,partialPath,good,unknown] [false,true,true,true,true,true]
    if m == "BTX+" then
      unless xs.contains civilian && !xs.any (·.front == "因果残片") do
        throw (IO.userError "覆盖混入制作")
    if m == "AHR" then
      unless (xs.filter (·.back.isSome)).length == 3 do throw (IO.userError "成对面")
    if m == "MC" then
      let rs ← IO.ofExcept (j.getObjValAs? (Array Lean.Json) "roster")
      let change := fun (i : Nat) (src : Lean.Json) =>
        j.setObjVal! "roster" (.arr (rs.set! i (rs[i]!.setObjVal! "sources" src)))
      let missing := change 2 (.arr #[])
      let wrongSource := change 2 (← IO.ofExcept (rs[3]!.getObjVal? "sources"))
      let r ← IO.ofExcept (Rule.Casting.decode missing)
      let s ← IO.ofExcept (Rule.Casting.decode wrongSource)
      let .null _ ← IO.ofExcept (Formal.read r "F2.获配") | throw (IO.userError "首来源")
      let .just _ ← IO.ofExcept (Formal.read r "F2.缺来源") | throw (IO.userError "漏检歧义")
      let .just _ ← IO.ofExcept (Formal.read s "F2.获配") | throw (IO.userError "错误来源")
      let .error _ := Rule.Casting.parse missing | throw (IO.userError "省写通过")
      let .unknown := checked wrongSource.compress allowAll | throw (IO.userError "未隔离")
    IO.println s!"{m} 普通卡 {xs.length}，必填 {g.p.slots.length}"
    seen := seen ++ [m]
  unless seen == ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "配置不全")

#eval sample
#print axioms Joint.SlotRelation.Input.roles_eq
#print axioms Joint.SlotRelation.Input.order
#print axioms Joint.SlotRelation.Input.fits
#print axioms Joint.SlotRelation.Input.exact_iff
#print axioms Joint.SlotRelation.Input.address
#print axioms Joint.SlotRelation.Input.length_ok
#print axioms Joint.SlotRelation.Input.necessary
#print axioms Joint.SlotRelation.padding
#print axioms Joint.SlotRelation.bag_iff
#print axioms Joint.SlotRelation.Formal.parsed
#print axioms Joint.SlotRelation.formal_iff
#print axioms Joint.SlotRelation.total
#print axioms Joint.SlotRelation.unique_tag
#print axioms Joint.SlotRelation.layer_scoped
#print axioms Joint.SlotRelation.witness
#print axioms Joint.SlotRelation.stable_row
#print axioms Joint.SlotRelation.built
#print axioms Joint.SlotRelation.restored
#print axioms Joint.SlotRelation.paused
#print axioms Joint.SlotRelation.scan_safe
#print axioms Joint.SlotRelation.position
#print axioms Joint.SlotRelation.fixed_iff
#print axioms Joint.SlotRelation.partial_kept
#print axioms Joint.SlotRelation.unknown_kept
#print axioms Joint.SlotRelation.formal_pause
#print axioms Joint.SlotRelation.universal
#print axioms Joint.SlotRelation.checked_safe
end SlotCheck
