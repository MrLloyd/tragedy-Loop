import Protagonist.ObservationRelation

namespace ObservationCheck
open Rule Machine Joint Joint.Support Joint.ObservationRelation

def a : Address := ⟨3,4⟩
def ev (ms : List Message) : Event := ⟨⟨.auto,[]⟩,ms,[],.finish "0" []⟩
def state (es : List Event) : State := ⟨[],.finish "0" [],es⟩
def choice (i : String) : Message := ⟨[i],"选择",[i]⟩
def seq01 := state [ev [choice "0"],ev [choice "1"]]
def seq10 := state [ev [choice "1"],ev [choice "0"]]
def both := state [ev [choice "0",choice "1"]]
def trio : Target := [⟨"0",[("选择",["0"])],[1,0]⟩,⟨"1",[("选择",["1"])],[0,1]⟩,
  ⟨"2",[],[0,0]⟩]
def one : Target := [⟨"0",[("选择",["0"])],[1]⟩]
def emptyCol : Target := [⟨"0",[],[]⟩]

def kept (h : Target) (s : State) (bs : List Bool) :=
  let d := cursors a h s
  let out := stable a d bs
  (live a d).all out.contains

def hit (h : Target) (s : State) (stop := true) := kept h s (tests h s stop)

#guard Key.decode (Key.encode ⟨10,1,0,some 0⟩) == ⟨10,1,0,some 0⟩
#guard Key.encode ⟨1,11,0,none⟩ != Key.encode ⟨11,1,0,some 0⟩
#guard (seatsFor "joint" true).toOption == some ["0","1","2"]
#guard !(seatsFor "joint" false).isOk
#guard hit trio seq01
#guard !hit trio seq10
#guard !hit trio both
#guard hit [⟨"0",[("选择",["0"])],[1]⟩,⟨"1",[("选择",["1"])],[1]⟩,⟨"2",[],[0]⟩] both
#guard [seq01,seq10,both].all (fun s => hit one s)
#guard hit emptyCol (state [])
#guard !hit one (state [])
#guard hit one (state []) false
#guard hit emptyCol (state [ev [choice "1"], ev []])
#guard !hit emptyCol both
#guard hit one (state (both.log ++ [ev []]))
#guard hit [⟨"0",[("资格",["a","b"])],[]⟩] (state [ev [⟨["0"],"资格",["b","a"]⟩]])
#guard !hit [⟨"0",[("选择",["0"])],[1,0]⟩] seq01
#guard !hit [⟨"0",[("选择",["0"])],[1]⟩,⟨"1",[],[0]⟩] both

-- 两列单独都有切点，整步发布却不能把第二席的消息挪回第一席之前。
def splitSeats := state [ev [⟨["0"],"商议",[]⟩],ev [⟨["1"],"商议",[]⟩]]
def mixed : Target := [⟨"0",[],[]⟩,⟨"1",[("商议",[])],[]⟩,⟨"2",[],[]⟩]
#guard hit emptyCol (atCut splitSeats 0)
#guard hit [⟨"1",[("商议",[])],[]⟩] splitSeats
#guard !(cuts splitSeats).any (fun i => hit mixed (atCut splitSeats i))

def batch (n : Nat) := ev (List.replicate n ⟨["0"],"商议",[]⟩)
def goal (n : Nat) : Target := [⟨"0",List.replicate n ("商议",[]),[]⟩]
def jump := state [batch 9,batch 2]
#guard hit (goal 9) (atCut jump 1)
#guard hit (goal 10) (atCut jump 1) false
#guard !(cuts jump).any (fun i => hit (goal 10) (atCut jump i))
#guard !hit (goal 10) jump false
#guard hit (goal 11) jump
#guard hit (goal 12) jump false
#guard !hit (goal 12) jump
#guard (reserve a (cursors a trio seq10)).flatten.all
  (stable a (cursors a trio seq10) (tests trio seq10 true)).contains

-- 正式制作经正式成功边取日志，初见按协议读回。
def sample (offset : Nat) : IO Unit := do
  let lines := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n"
  let j ← IO.ofExcept ((Lean.Json.parse lines[offset]!).bind (·.getObjVal? "config"))
  let ls ← IO.ofExcept ((Lean.Json.parse lines[offset+1]!).bind (·.getObjValAs? (List Lean.Json) "labels"))
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra j)
  let mut t := root
  for l in ls do
    t ← IO.ofExcept (Protocol.takeStep Round.program t l)
    if (visible t "0").any (·.1 == "手牌") then break
  unless (visible t "0").any (·.1 == "手牌") do throw (IO.userError "缺少复原")
  for s in [root,t] do
    for id in ["0","1","2","joint"] do
      let wire ← IO.ofExcept (Protocol.groupedView Round.program s j id (id == "joint") s.log.length)
      let .accepted q ← IO.ofExcept (intake ((wire.setObjVal! "audience" (.str id)).setObjVal!
        "authorized" (.bool (id == "joint")))) | throw (IO.userError "未受理")
      let bad := {q with header := {q.header with days := q.header.days + 1}}
      unless exactView q.target s && kept q.target s (historyTests q j root s) &&
          !kept q.target s (historyTests bad j root s) do throw (IO.userError id)
  IO.println s!"第 {offset+1} 行，零步与 {t.log.length} 步，四种授权和错误初见通过"

#eval sample 0
#eval sample 84
#guard kept one both (upper [none,some true])
#guard !kept one both (upper [none,some false])
#print axioms upper_iff
#print axioms slices_iff
#print axioms history_models
#print axioms history_pause
#print axioms Key.restore
#print axioms Key.unique
#print axioms delta
#print axioms models_iff
#print axioms table_scoped
#print axioms reserve_safe
#print axioms stable_iff
#print axioms Joint.ObservationRelation.edge_iff
#print axioms at_point
#print axioms history_iff
#print axioms original_iff
end ObservationCheck
