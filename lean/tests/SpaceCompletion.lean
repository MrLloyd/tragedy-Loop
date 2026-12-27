import Space.Completion
open Rule.Space

#print axioms Rule.Space.Registry.issue_fresh
#print axioms Rule.Space.Registry.due_conservation
#print axioms Rule.Space.Registry.due_good
#print axioms Rule.Space.Registry.collected
#print axioms Rule.Space.Registry.collected_once
#print axioms Rule.Space.Registry.finish_good
#print axioms Rule.Space.Registry.inline_one
#print axioms Rule.Space.Registry.cut_no_completion
#print axioms Rule.Space.Registry.no_second_return

def verify (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def main : IO Unit := do
  let init : Registry Nat Nat := {}
  let (a,b) := init.issue
  let (z,c) := b.issue
  let one : Addr Nat := ⟨1,77⟩
  let two : Addr Nat := ⟨2,88⟩
  let t : Ticket Nat := ⟨a,2,one⟩
  let later : Ticket Nat := ⟨z,5,two⟩
  verify ((c.delay ⟨a,0,one⟩).isNone && (c.delay ⟨9,1,one⟩).isNone) "同刻自排或悬空来源"
  let some q := c.delay t >>= (·.delay t) >>= (·.delay later)
    | throw (IO.userError "合法延迟错误")
  verify (q.advance 3).isNone "跨过未处理的任务"
  let some u := q.advance 2 | throw (IO.userError "到期入口错误")
  let (ready,v) := u.takeDue
  verify (ready == [t,t] && v.agenda == [later] && v.takeDue.1.isEmpty &&
    (v.delay t).isNone && (v.advance 5).isSome) "到期先取、保重、再次登记或余项错误"
  let ds : List (Signal Nat Nat) := [⟨a,1,one⟩,⟨a,2,two⟩,⟨a,1,one⟩]
  let some (out,p) := v.collect ds | throw (IO.userError "同批触发失败")
  verify (out == ds.take 2 && (p.collect ds) == some ([],p)) "同批漏登记或重复执行"
  verify ((p.collect [⟨9,1,one⟩]).isNone) "未登记来源"
  let short : Tail Nat Nat := ⟨a,[],[(3,one)]⟩
  let long : Tail Nat Nat := ⟨z,[two],[(4,two)]⟩
  let lock := exitAt (some 5) true
  verify (lock == .locked 5 && exitAt (none : Option Nat) true == .leave) "锁胜优先"
  let some r := p.finish lock [short,long] | throw (IO.userError "来源尾失败")
  verify (r.pending == [] && r.signals == [⟨a,3,one⟩] &&
    r.book.closed == [(z,.interrupted),(a,.complete)] && r.book.marked == (a,3)::p.marked &&
    r.book.agenda == [later]) "短列完成、长列截断、单条内联触发或延迟保留"
  verify (r.book.finish lock [short,long] == some ⟨[],[],r.book⟩) "重复完成"
  let some normal := p.finish (Exit.continueAt (β := Nat)) [short,long]
    | throw (IO.userError "正常续段失败")
  verify (normal.pending == [long] && normal.signals == [⟨a,3,one⟩] &&
    normal.book.closed == [(a,.complete)]) "正常续段丢失"
  IO.println "通过同批双触发、延迟保重、先取尽、阻止自排、短列完成、续段中断、锁胜、内联及重复返回。"
