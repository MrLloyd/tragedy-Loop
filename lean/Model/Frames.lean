import Model.Batch
namespace Forward

structure Timing where
  loop : Nat
  day : Nat
  point : String
  deriving DecidableEq, Repr, Inhabited

structure Job where
  name : String
  args : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- 记录可以包含任意文本，续帧只能包含下列可执行指令。 -/
structure Use where
  user : String
  actor : String
  index : String
  origin : String
  later : String
  params : List String
  deriving DecidableEq, Repr

def Use.args (u : Use) := u.user :: u.actor :: u.index :: u.origin :: u.later :: u.params

inductive Segment where
  | «空»
  | «加二不安»
  | «他人密»
  | «他人友»
  | «减二友»
  | «自移»
  | «实区密»
  | «自杀»
  | «谋杀»
  | «连续杀人»
  | «冲动杀人»
  | «送葬»
  | «疯狂杀人»
  | «远距离杀人»
  | «医院事故»
  | «恐怖袭击»
  | «蝴蝶效应»
  | «邪气污染»
  | «希望之光»
  | «隙间的阳光»
  | «绝望之暗»
  | «伪装自杀»
  | «伪造事件»
  | «暴乱»
  | «破局»
  | «自白»
  | «阴谋活动»
  | «空想事件»
  | «前兆»
  | «可疑信件»
  | «禁移登记»
  | «封锁»
  | «银色子弹»
  | «亵渎杀人»
  | «孤守»
  | «群众死亡»
  | «五尸»
  | «版图密»
  | «疯狂之夜»
  | «言灵诅咒»
  | «诅咒活化»
  | «发现»
  | «廷达罗斯之嗅»
  | «灭绝之火»
  | «集体自杀»
  | «奇点»
  | «可移动世界»
  | «次元转换»
  | «歪曲»
  | «三种»
  | «同区密»
  | «遗言»
  | «代理»
  | «代理死亡»
  | «骤变»
  deriving DecidableEq, Repr

def Segment.text : Segment → String
  | .«空» => "空"
  | .«加二不安» => "加二不安"
  | .«他人密» => "他人密"
  | .«他人友» => "他人友"
  | .«减二友» => "减二友"
  | .«自移» => "自移"
  | .«实区密» => "实区密"
  | .«自杀» => "自杀"
  | .«谋杀» => "谋杀"
  | .«连续杀人» => "连续杀人"
  | .«冲动杀人» => "冲动杀人"
  | .«送葬» => "送葬"
  | .«疯狂杀人» => "疯狂杀人"
  | .«远距离杀人» => "远距离杀人"
  | .«医院事故» => "医院事故"
  | .«恐怖袭击» => "恐怖袭击"
  | .«蝴蝶效应» => "蝴蝶效应"
  | .«邪气污染» => "邪气污染"
  | .«希望之光» => "希望之光"
  | .«隙间的阳光» => "隙间的阳光"
  | .«绝望之暗» => "绝望之暗"
  | .«伪装自杀» => "伪装自杀"
  | .«伪造事件» => "伪造事件"
  | .«暴乱» => "暴乱"
  | .«破局» => "破局"
  | .«自白» => "自白"
  | .«阴谋活动» => "阴谋活动"
  | .«空想事件» => "空想事件"
  | .«前兆» => "前兆"
  | .«可疑信件» => "可疑信件"
  | .«禁移登记» => "禁移登记"
  | .«封锁» => "封锁"
  | .«银色子弹» => "银色子弹"
  | .«亵渎杀人» => "亵渎杀人"
  | .«孤守» => "孤守"
  | .«群众死亡» => "群众死亡"
  | .«五尸» => "五尸"
  | .«版图密» => "版图密"
  | .«疯狂之夜» => "疯狂之夜"
  | .«言灵诅咒» => "言灵诅咒"
  | .«诅咒活化» => "诅咒活化"
  | .«发现» => "发现"
  | .«廷达罗斯之嗅» => "廷达罗斯之嗅"
  | .«灭绝之火» => "灭绝之火"
  | .«集体自杀» => "集体自杀"
  | .«奇点» => "奇点"
  | .«可移动世界» => "可移动世界"
  | .«次元转换» => "次元转换"
  | .«歪曲» => "歪曲"
  | .«三种» => "三种"
  | .«同区密» => "同区密"
  | .«遗言» => "遗言"
  | .«代理» => "代理"
  | .«代理死亡» => "代理死亡"
  | .«骤变» => "骤变"

structure SegmentPair where
  left : Segment
  right : Option Segment := none
  deriving DecidableEq, Repr

structure EffectPlan where
  code : String
  mode : String
  virtual : String
  first : String
  second : String
  prev : String
  prev2 : String
  part : SegmentPair
  rest : List SegmentPair
  deriving DecidableEq, Repr

inductive Completion where
  | normal (args : List String)
  | use (u : Use)
  | event (key a b : String)
  | opening (key : String)
  deriving DecidableEq, Repr

def Completion.record : Completion → Job
  | .normal args => ⟨"完成",args⟩
  | .use u => ⟨"友好完成",u.args⟩
  | .event key a b => ⟨"事件完成",[key,a,b]⟩
  | .opening key => ⟨"轮初完成",[key]⟩

def Completion.trigger : Completion → Bool
  | .normal _ => false
  | .use _ | .event .. | .opening _ => true

inductive ActionOp where
  | openingForced | openingMenu | appear | morning | startPlay | place (index : Option Hero)
  | flip | directions | cult | increase (ignore : List String) | decrease (ignore : List String)
  | collect | exitStep
  deriving DecidableEq, Repr

inductive EndOp where
  | loopEnd | reward | snapshot | branch | deduction
  deriving DecidableEq, Repr

inductive PhaseOp where
  | rotate | nextDay | dusk | detach (ids : List String)
  | forced | death (args : List String) | world (actor : String)
  deriving DecidableEq, Repr

inductive EventOp where
  | event | area (plan : EffectPlan) | effect (plan : EffectPlan)
  | phenomenon (start : Nat) (title : String) | endEvent | toRotation
  deriving DecidableEq, Repr

inductive FollowOp where
  | delegate (user actor index : String)
  | invoke (title : String)
  | revive (user target : String)
  | meter (amount : String)
  | publish (key : String)
  | ninja (actor : String)
  | transfer (user target : String)
  deriving DecidableEq, Repr

inductive FriendOp where
  | refuse (inner : Bool) (u : Use)
  | use (u : Use)
  | finishUse (start : Nat) (u : Use)
  | next (op : FollowOp)
  | wizard
  deriving DecidableEq, Repr

inductive Program where
  | action (op : ActionOp)
  | ending (op : EndOp)
  | phase (op : PhaseOp)
  | incident (op : EventOp)
  | friend (op : FriendOp)
  | post (source : Completion)
  | optional
  | corpse (user actor key : String)
  deriving DecidableEq, Repr

structure Delayed where
  due : Timing
  source : Nat
  payload : Job
  deriving DecidableEq, Repr

def takeDue (t : Timing) (tasks : List Delayed) : List Job × List Delayed :=
  ((tasks.filter (·.due == t)).map Delayed.payload,tasks.filter (·.due != t))

structure Frozen where
  index : Nat
  source : String
  before : Board
  requests : List Request
  moves : List Move := []
  remaining : List Program := []
  completion : List Completion := []
  messages : List Message := []
  writes : List Job := []
  deriving DecidableEq, Repr

inductive Frame where
  | run (job : Program)
  | submit (batch : Frozen)
  | tail (batch : Frozen)
  | resumeAt (batch : Frozen)
  | completed (batch : Frozen)
  deriving DecidableEq, Repr

structure Applied where
  result : Commit
  follow : Option String
  actual : List (String × String × String × Bool)
  deriving DecidableEq, Repr

def Frame.execute (c : Config) (b : Board) (limits : Limits) (used : List Nat)
    (f : Frame) : Except String (List Applied) := do
  let .submit batch := f | throw "当前位置不能提交"
  if used.contains batch.index || b != batch.before then throw "重复或过期提交"
  let opts := movementOptions c b limits batch.moves
  if opts.isEmpty then throw "Q3 目的地不相容"
  let result ← commit c b limits batch.requests
  return opts.map fun m =>
    ⟨{result with board := {result.board with loc := m.locations}},m.follow,m.actual b batch.moves⟩

def Frame.after (batch : Frozen) (mandatory : List Program) (stack : List Frame) :=
  -- 已提交的请求保留在原边的日志中，续帧只保留后续需要的字段。
  mandatory.map Frame.run ++ .tail {batch with requests := [],moves := []} :: stack

def Frame.resume (interrupted : Bool) (f : Frame) : List Frame × List Job :=
  match f with
  | .tail a =>
    if !a.remaining.isEmpty then ([.resumeAt a],[])
    else if !a.completion.isEmpty then ([.completed a],a.completion.map Completion.record)
    else ([],[])
  | .resumeAt a =>
    if interrupted then ([],[⟨"中断",[a.source]⟩]) else (a.remaining.map Frame.run,[])
  | .completed a => ((a.completion.filter Completion.trigger).map (fun j => .run (.post j)),[])
  | _ => ([],[])

end Forward
