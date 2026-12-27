import Calculus.Book
namespace Rule.Priority
/-- 一次调用处理一个命题。参数为命题键、可能值全集、有来源的约束序列。
    约束含来源、命题、优先数、适用位、例外位和允许值集。 -/
def src := Ty.key "来源"
def propKey := Ty.key "命题"
def clause (t : Ty) := Ty.pair src (.pair propKey (.pair .nat (.pair .bit (.pair .bit (.many .set t)))))
def input (t : Ty) := Ty.pair propKey (.pair (.many .set t) (.many .seq (clause t)))
def output (t : Ty) := Ty.pair (.many .set t) (.many .set src)
def k := E.first (.var "命题输入")
def xs := E.second (.second (.var "命题输入"))
def before := E.first (.var "层结果")
def row := E.var "项"
def level := row.second.second.first
def active := row.second.second.second.first
def exc := row.second.second.second.second.first
def allowed := row.second.second.second.second.second

def share :=
  E.fold "值" "有交" (.un (.cast .seq) before) (.b false)
    (.bin .or (.var "有交") (.has allowed (.var "值")))

def applicable :=
  E.bin .and active (.bin .and (.eq k row.second.first)
    (.bin .and (.eq level (.bin .add (.var "层") (.n 1))) share))

def layer (t : Ty) :=
  E.fold "项" "适用" xs (.empty .seq (clause t))
    (.cond applicable (.cat (.var "适用") (.one .seq row)) (.var "适用"))

def exceptions :=
  E.fold "项" "覆盖" (.var "本层") (.b false) (.bin .or (.var "覆盖") exc)

def selected (t : Ty) :=
  E.fold "项" "选中" (.var "本层") (.empty .seq (clause t))
    (.cond (.bin .or (.un .not (.var "有覆盖")) exc)
      (.cat (.var "选中") (.one .seq row)) (.var "选中"))

def intersection (t : Ty) :=
  E.fold "值" "交" (.un (.cast .seq) before) (.empty .set t)
    (.cond (.fold "项" "满足" (.var "取用") (.b true)
      (.bin .and (.var "满足") (.has allowed (.var "值"))))
      (.cat (.var "交") (.one .set (.var "值"))) (.var "交"))

def causes :=
  E.fold "项" "来源集" (.var "取用") (.empty .set src)
    (.cat (.var "来源集") (.one .set row.first))

def step (t : Ty) :=
  E.cond (.eq before.size (.n 0)) (.var "层结果")
    (.bind "本层" (layer t) (.bind "有覆盖" exceptions (.bind "取用" (selected t)
      (.bind "交集" (intersection t) (.pair (.var "交集")
        (.cond (.eq (.size (.var "交集")) (.n 0)) causes (.empty .set src)))))))

def solve (t : Ty) (key : String) : Formula :=
  ⟨key,"命题输入",input t,output t,
    .fold "层" "层结果" (.un .range (.n 6))
      (.pair (.first (.second (.var "命题输入"))) (.empty .set src)) (step t)⟩

/-- G7 许可与拒绝优先级。按布尔候选集合求交。 -/
def permission : Formula := solve .bit "G1.许可"
def option (id : String) (p : Nat) (on exception : E) (values : List Bool) : E :=
  .one .seq (.pair (.key "来源" id) (.pair (.key "命题" "拒绝")
    (.pair (.n p) (.pair on (.pair exception (.lit (.pack .set .bit (values.map V.b))))))))

def refusal : Formula :=
  let flags := E.var "许可"
  let forbidden := flags.first
  let mandatory := flags.second.first
  let normal := flags.second.second
  let permitted := E.bin .and (.un .not forbidden) normal
  let a := option "通用" 6 (.un .not normal) (.b false) [false]
  let b := option "无视" 4 permitted (.b false) [false,true]
  let c := option "必定" 4 (.bin .and permitted mandatory) (.b true) [true]
  let d := option "免拒" 4 forbidden (.b true) [false]
  ⟨"G7.拒绝","许可",.pair .bit (.pair .bit .bit),output .bit,
    .call "G1.许可" (.pair (.key "命题" "拒绝")
      (.pair (.lit (.pack .set .bit [.b false,.b true])) (.cat (.cat a b) (.cat c d))))⟩
end Rule.Priority
