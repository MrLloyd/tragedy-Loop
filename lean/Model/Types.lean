namespace Forward

structure Character where
  uid : String
  name : String
  starts : List String
  forbidden : List String
  attrs : List String
  limit : Option Nat
  abilities : List (Nat × Bool)

structure Role where
  front : String
  back : Option String := none
  deriving DecidableEq, Repr, Inhabited

structure Rule where
  key : String
  uid : String
  y : Bool
  name : String
  slots : List (Role × Nat)

structure Identity where
  key : String
  uid : String
  name : String
  cap : Option Nat
  traits : List String

inductive EventName where
  | «不安扩散»
  | «医院事故»
  | «失踪»
  | «散播»
  | «自杀»
  | «谋杀»
  | «远距离杀人»
  | «蝴蝶效应»
  | «邪气污染»
  | «希望之光»
  | «绝望之暗»
  | «伪装自杀»
  | «伪造事件»
  | «暴乱»
  | «破局»
  | «自白»
  | «连续杀人»
  | «阴谋活动»
  | «前兆»
  | «可疑信件»
  | «封锁»
  | «恐怖袭击»
  | «猎奇杀人»
  | «银色子弹»
  | «亵渎杀人»
  | «孤守»
  | «死者默示录»
  | «污秽溢出»
  | «疯狂之夜»
  | «言灵诅咒»
  | «诅咒活化»
  | «送葬»
  | «发现»
  | «廷达罗斯之嗅»
  | «灭绝之火»
  | «疯狂杀人»
  | «集体自杀»
  | «冲动杀人»
  | «奇点»
  | «次元断层»
  | «次元歪曲»
  | «次元转换»
  | «空想事件»
  | «遗失物»
  | «遗言»
  | «隙间的阳光»
  | «代行者»
  | «骤变»
  deriving DecidableEq, Repr

def EventName.text : EventName → String
  | .«不安扩散» => "不安扩散"
  | .«医院事故» => "医院事故"
  | .«失踪» => "失踪"
  | .«散播» => "散播"
  | .«自杀» => "自杀"
  | .«谋杀» => "谋杀"
  | .«远距离杀人» => "远距离杀人"
  | .«蝴蝶效应» => "蝴蝶效应"
  | .«邪气污染» => "邪气污染"
  | .«希望之光» => "希望之光"
  | .«绝望之暗» => "绝望之暗"
  | .«伪装自杀» => "伪装自杀"
  | .«伪造事件» => "伪造事件"
  | .«暴乱» => "暴乱"
  | .«破局» => "破局"
  | .«自白» => "自白"
  | .«连续杀人» => "连续杀人"
  | .«阴谋活动» => "阴谋活动"
  | .«前兆» => "前兆"
  | .«可疑信件» => "可疑信件"
  | .«封锁» => "封锁"
  | .«恐怖袭击» => "恐怖袭击"
  | .«猎奇杀人» => "猎奇杀人"
  | .«银色子弹» => "银色子弹"
  | .«亵渎杀人» => "亵渎杀人"
  | .«孤守» => "孤守"
  | .«死者默示录» => "死者默示录"
  | .«污秽溢出» => "污秽溢出"
  | .«疯狂之夜» => "疯狂之夜"
  | .«言灵诅咒» => "言灵诅咒"
  | .«诅咒活化» => "诅咒活化"
  | .«送葬» => "送葬"
  | .«发现» => "发现"
  | .«廷达罗斯之嗅» => "廷达罗斯之嗅"
  | .«灭绝之火» => "灭绝之火"
  | .«疯狂杀人» => "疯狂杀人"
  | .«集体自杀» => "集体自杀"
  | .«冲动杀人» => "冲动杀人"
  | .«奇点» => "奇点"
  | .«次元断层» => "次元断层"
  | .«次元歪曲» => "次元歪曲"
  | .«次元转换» => "次元转换"
  | .«空想事件» => "空想事件"
  | .«遗失物» => "遗失物"
  | .«遗言» => "遗言"
  | .«隙间的阳光» => "隙间的阳光"
  | .«代行者» => "代行者"
  | .«骤变» => "骤变"

structure Incident where
  key : String
  uid : String
  kind : EventName

def Incident.name (e : Incident) := e.kind.text

structure Action where
  key : String
  uid : String
  copies : Nat
  limited : Bool
  availability : String

inductive Seat where
  | author
  | hero (i : Fin 3)
  deriving DecidableEq, Repr, Inhabited

structure Card where
  owner : Seat
  kind : String
  serial : Nat
  positive : serial > 0
  deriving DecidableEq, Repr

/-- F7 多重集按逐点重数比较。 -/
def multiplicity [DecidableEq α] (xs : List α) (a : α) := xs.count a

def bagEq [DecidableEq α] (xs ys : List α) : Bool :=
  (xs ++ ys).all fun a => multiplicity xs a == multiplicity ys a

def setEq [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

def boards := ["医院","神社","都市","学校"]
def modules := ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"]

end Forward
