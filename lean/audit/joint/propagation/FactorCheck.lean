import Protagonist.FactorJoin

open Joint.Support Joint.Support.Network

def axis (i : Nat) : Axis := (toString i,["0","1"])

def edge (i j : Nat) (op : String → String → Bool) : Factor :=
  if h : (axis i).1 ≠ (axis j).1 then
    .binary s!"{i} → {j}" (axis i) (axis j) h op
  else .unary "同位" (axis i) fun x => op x x

def chain (n : Nat) := (List.range n).map fun i => edge i (i+1) (· == ·)

def check (ok : Bool) (tag : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"失败 {tag}"
  IO.println s!"通过 {tag}"

def main : IO Unit := do
  let n := 32
  let axes := (List.range (n+1)).map axis
  let b := seed axes
  let rs := chain n
  let cycle := rs ++ [edge n 0 (· == ·)]
  let last := Factor.unary "末端" (axis n) (· == "1")
  let fs := rs ++ [last]
  let state := build 7 b fs
  let done := run state
  let expect := axes.map (·.1,"1")
  check (done.domain == expect && done.trail.length == n+1) "长链逆向回唤 32 次"
  check ((run (build 7 b cycle)).domain == b.domain &&
    (run (build 7 b (cycle ++ [last]))).domain == expect) "环无证据不删，带证据传回"
  let s := BuildScan.advance 2 state
  check (s.original.domain == b.domain && s.built.isEmpty && s.offset == 2) "表未成前不提交"
  let t := BuildScan.advance 11 s
  check ((run t).domain == done.domain && (run (BuildScan.advance 13 state)).domain == expect)
    "建表分段恢复"
  let tables := fs.map Factor.table
  let p := pump tables b tables 8
  check ((Joint.Support.resume tables p (budget tables b - 8)).branch.domain == expect)
    "表间暂停"
  let table := (edge 0 1 (· == ·)).table
  let cursor := RowScan.start ⟨[("0","1"),("1","1")],[]⟩ table []
  let pause := cursor.advance 1
  check (!pause.todo.isEmpty && pause.commit.domain == cursor.old.domain &&
    (pause.advance 1).kept == [("0","1")] && pause.finish.domain == cursor.old.domain)
    "首行无支持，末行支持"
  let x := seed [axis 0,axis 1,axis 2]
  let odd := [edge 0 1 (· != ·),edge 1 2 (· != ·),edge 2 0 (· != ·)]
  check ((run (build 0 x odd)).domain == x.domain &&
    (support 0 x odd []).isNone) "逐表稳定且联立无解"
  check ((support 0 x (chain 2) [("0","0"),("2","1")]).isNone &&
    (support 0 x (chain 2) [("0","0"),("2","0")]) == some [0,0])
    "外参同取与原行号"
  check ((strengthen 7 b rs [last] []).domain == expect) "动态增表"
  let u := seed [("0",["★","⊥","0","1"])]
  let r := Factor.unary "已定排除" ("0",["★","⊥","0","1"]) (· != "0")
  check ((run (build 7 u [r])).domain == [("0","★"),("0","⊥"),("0","1")])
    "未知、停用和零分离"
  let e := Factor.guard "假" "0" false
  check ((support 7 b [e] []).isNone && (run (build 7 b [e])).domain == b.domain.drop 2)
    "哨兵空表"
  let empty := Factor.unary "空轴" ("0",[]) (fun _ => true)
  check ((support 8 b [empty] []).isNone && (support 8 b [] []) == some []) "空轴与空表族"
  let prev := Factor.unary "旧" (axis 0) (· == "0")
  let fresh := Factor.unary "新" (axis 0) (· == "1")
  check ((support 0 b [prev] [("0","1")]).isNone &&
    (support 1 b [fresh] [("0","1")]).isSome) "换版从原域重建"

#print axioms Joint.Support.Network.support_iff
#print axioms Joint.Support.Network.strengthen_safe
#print axioms Joint.Support.Network.stable
#print axioms Joint.Support.Network.resume
#print axioms Joint.Support.RowScan.finish_resume
#print axioms Joint.Support.propagate_complete
