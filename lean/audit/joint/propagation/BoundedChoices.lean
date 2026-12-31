import Protagonist.Protocol
import audit.joint.propagation.BoundedHistory
import audit.joint.propagation.BoundedRules

/-! 追加跨席组界和未抵达的同键异耗支。驱动在临时目录复用有界验收声明。 -/
namespace Audit.BoundedChoices
open Lean Rule Machine Joint Audit.Bounded

def setup (j : Json) : IO Session := do
  let .accepted q ← IO.ofExcept (intake j) | throw (IO.userError "目标未受理")
  IO.ofExcept (installGrant j (← IO.ofExcept (Session.start q 1 [])))

def LL (lines : Array String) (line d : Nat) : IO (Json × State × State) := do
  let cfg ← IO.ofExcept (Json.parse lines[line-1]!)
  let c := atKey cfg "config"
  let labels := arrayList (atKey (← IO.ofExcept (Json.parse lines[line]!)) "labels")
  let s ← play (← init c) (labels.take 139)
  let t ← play s ((labels.drop 139).take (d-139))
  check (t.log.length == d) "LL 轨迹长度"
  return (c,s,t)

/-- 原始端逐次重新取域。若已到达目标或尚有多种延伸，便不能当作本项反证。 -/
def forcedConflict (g : Goal) (s : State) : IO Nat := do
  let mut u := s
  for k in [:80] do
    check (!complete g u) "确定段内漏掉合法停点"
    let [act] ← IO.ofExcept (enabled Round.program u)
      | throw (IO.userError "未遇矛盾已经出现非单值分支")
    u ← IO.ofExcept (step Round.program u act)
    if !compatible g u then return k+1
  throw (IO.userError "确定段复核未抵达失配")

def localTest (c : Json) (s t : State) (line : Json) (expectOwn : Bool) : IO Session := do
  let base ← setup line
  let w := c.compress
  let r ← exhaust s 1
  let init := {base with table := {base.table with decks := [(w,.seed s)]}}
  let x ← full init w 1
  let g ← expect line c s
  let count ← Audit.BoundedRules.inspectWindow "LL 140" w g r x false
  let some deck := x.table.decks.lookup w | throw (IO.userError "缺 LL 串")
  let some act := t.log[139]? | throw (IO.userError "缺 LL 140 实参")
  let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "无 LL 域")
  let mut depths := []
  for p in r.states do
    if compatible g p && !deck.ordered.contains p then
      let some e := p.log.getLast? | throw (IO.userError "根不可被暂缓")
      let h := x.plan.q.target
      check ((Action.rows h s n []).contains e.label.values &&
        EffectSupport.keep h s n e.label.values && !Interval.keep h s n e.label.values)
        "LL 未由确定段造成差异"
      depths := depths ++ [← forcedConflict g p]
  check (depths.length == count.2.2) "LL 暂缓未核完"
  echo s!"LL {t.log.length} 席{base.plan.q.audience} 目标留={expectOwn} 140步未访{count.2.1} 其中相容暂缓{depths.length} 确定段失配步数{depths.eraseDups}"
  check (((Action.rows x.plan.q.target s n []).contains act.label.values == expectOwn) &&
    ((deck.ordered.map path).contains ((path t).take 140) == expectOwn))
    "LL 先后、同时或反序筛选错误"
  return x

def groups : IO Unit := do
  let lines := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n" |>.toArray
  let (a,s,u) ← LL lines 85 158
  let (b,t,v) ← LL lines 99 150
  let p ← wire a u "joint"
  let q ← wire b v "joint"
  let gs ← IO.ofExcept (p.getObjValAs? (List (List Nat)) "choiceGroups")
  let initial := gs.dropLast.dropLast
  check (gs == initial ++ [[1,0,0],[0,1,0]] &&
    atKey q "choiceGroups" == toJson (initial ++ [[1,1,0]]) &&
    ((← setup p).plan.q.target.map Joint.View.msgs == (← setup q).plan.q.target.map Joint.View.msgs))
    "LL 逐列相同，组界有别"
  let rev := p.setObjVal! "choiceGroups" (toJson (initial ++ [[0,1,0],[1,0,0]]))
  let old ← localTest a s u p true
  let _ ← localTest b t v q true
  for h in [rev,q] do
    let _ ← localTest a s u h false
    let append := (h.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson 1)
    let (rejected,_) ← submit (some old) append "invalid"
    check (unchanged old rejected) "拒绝重组后有残留"
  for h in [rev,p] do
    let _ ← localTest b t v h false
  for id in ["0","1","2"] do
    let single ← wire a u id
    let (reopened,answer) ← submit (some old) single
    let (cold,coldReply) ← submit none single
    check (reopened.version == 2 && reopened.plan.q.target.map Joint.View.seat == [id] &&
      reopened.anchors.isEmpty && reopened.prior.isEmpty && reopened.recovery.isEmpty &&
      reopened.turn == cold.turn && reopened.keys == cold.keys &&
      answer.setObjVal! "version" (toJson 1) == coldReply) "联合后重开单席泄漏旧授权"
    let _ ← localTest a s u single true
    let _ ← localTest b t v single true
    echo s!"LL {id} 分组反序及重开单席通过"

def compareDelay (title w : String) (r : Raw) (line c : Json) (s : Session) (fast : Bool) :
    IO (Nat × Nat × Nat) := do
  let g ← expect line c r.root
  let some deck := s.table.decks.lookup w | throw (IO.userError "遗漏原串")
  let d ← Audit.BoundedRules.inspectWindow title w g r s fast
  let left := r.states.filter (fun t => compatible g t && !deck.ordered.contains t)
  check (left.length == d.2.2) "暂缓数目不符"
  for p in left do
    let some e := p.log.getLast? | throw (IO.userError "根不可被暂缓")
    let some parent := deck.ordered.find? (fun t => t.log == p.log.dropLast)
      | throw (IO.userError "本例应只暂缓一个确定段的首行")
    let some n ← IO.ofExcept (normalize Round.program parent) | throw (IO.userError "无原始父节点")
    let ls ← IO.ofExcept (enabled Round.program p)
    let [a] := ls | throw (IO.userError "本例应只剩确定性后继")
    let t ← IO.ofExcept (step Round.program p a)
    let h := s.plan.q.target
    check ((Action.rows h parent n []).contains e.label.values &&
      EffectSupport.keep h parent n e.label.values &&
      !Interval.keep h parent n e.label.values &&
      !complete g p && !compatible g t && r.states.contains t)
      "非确定段反馈所致或仍有相容后继"
  echo s!"{title} 全相容中间史差集 漏 {left.length} 多 0，逐行确定段无延伸，实际 {deck.ordered.length} 史"
  return d

def reserve : IO Unit := do
  let l ← read "audit/joint/fixtures/same.json"
  let m ← read "audit/joint/fixtures/spent.json"
  let c := atKey l "config"
  check (c == atKey m "config") "异耗剧本不同"
  let w := c.compress
  let r ← init c
  let xs := arrayList (atKey l "labels")
  let y ← play r (arrayList (atKey m "labels"))
  let p ← play r (xs.take 89)
  let x ← play p ((xs.drop 89).take 1)
  let z ← play x (xs.drop 90)
  let old ← wire c y "joint"
  let ext ← wire c z "joint" 1
  let base ← setup old
  let g ← expect old c r
  check (complete g y && complete g x && path y != path x && y.log.length == 90 &&
    p.log.length == 89 && z.log.length == 92 &&
    x.now.lookup "completed" != y.now.lookup "completed") "同观异耗样例前提"
  let deck : Frontier.Deck := {todo := [Frontier.newLeaf y,Frontier.newLeaf p]}
  let held := base.accept [⟨w,c,y⟩] {base.table with decks := [(w,deck)]}
  check (held.saved.length == 1 && !deck.ordered.contains x) "另一支本应尚未抵达"
  let a ← exhaust p 3
  let b ← exhaust y 2
  let all : Raw := ⟨r,92,a.states ++ b.states⟩
  let f ← evaluate all ext c
  check (f.stops.contains z && f.stops.all fun h => starts x.log h.log) "只有未耗支应获支持"
  let (next,rep) ← submit (some held) ext
  let new ← compareDelay "FS 旧命中已耗" w all ext c next true
  let [result] := arrayList (atKey rep "results") | throw (IO.userError "应发布一个键")
  check (atKey result "key" == .str (refKey c) && atKey rep "complete" == .bool false &&
    atKey result "key" == .str (refKey (atKey result "candidate"))) "FS 发布键有误"
  let empty ← setup (← wire c z "joint")
  let trial := {empty with table := {empty.table with decks := [(w,deck)]}}
  let fresh ← full trial w 3
  let now ← compareDelay "FS 对相同父状态独立展开" w all ext c fresh false
  check (now == new && next.keys == held.keys && next.saved.all (·.state != y)) "未访支或旧键有误"
  echo s!"FS 旧命中已耗，未耗支只到 89。原前缀 {all.states.length}，停点、未访、相容暂缓，追加 {repr new}，新算 {repr now}"

def runAll : IO Unit := do
  reserve
  groups

end Audit.BoundedChoices
