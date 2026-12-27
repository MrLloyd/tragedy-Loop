import Calculus.Syntax

/-! 项目裁定。所有席采用同一个布尔表达。K、C 分别是完整请求键与该席可见的实质条件类型。
    输入为 ((是否 WM,(真实槽,C)),((纯主动升槽,可选 K),序列 ((边后槽,C),该边拒绝的可选 K)))。
    无槽配置槽分量不变。检查所有原始边，拒绝记在边后，成功按 G7 原有次数处理。 -/
namespace Rule.Retry

def rowTy (k c : Ty) : Ty := .pair (.pair .nat c) (.opt k)
def argTy (k c : Ty) : Ty :=
  .pair (.pair .bit (.pair .nat c)) (.pair (.pair .bit (.opt k)) (.many .seq (rowTy k c)))

def wm : E := .first (.first (.var "输入"))
def now : E := .second (.first (.var "输入"))
def intent : E := .first (.second (.var "输入"))
def history : E := .second (.second (.var "输入"))
def hit : E :=
  let old := E.first (.var "边")
  let bothHigh := E.bin .and
    (.bin .and wm (.bin .le (.n 30) (.first now))) (.bin .le (.n 30) (.first old))
  let equal := E.bin .and (.eq (.second now) (.second old))
    (.bin .or (.eq (.first now) (.first old)) bothHigh)
  .bin .and equal (.bin .or (.var "曾拒绝") (.eq (.second intent) (.second (.var "边"))))

def seen : E := .fold "边" "曾拒绝" history (.b false) hit

def allow : E :=
  .bin .or (.bin .and wm (.bin .lt (.first now) (.n 30)))
    (.un .not (.bin .or (.bin .and wm (.first intent))
      (.bin .and (.un .present (.second intent)) seen)))

def formula (k c : Ty) : Formula :=
  ⟨"项目裁定.有效声明", "输入", argTy k c, .bit, allow⟩

/-- 供规则表绑定的标准积。目标和模式、后段锁定值及其余实参保序。
    C 最后一项按当前请求所依赖的可见盘及许可字段实例化。 -/
def requestTy : Ty :=
  .pair (.key "席") (.pair (.key "卡") (.pair .nat (.pair (.key "模式")
    (.pair (.many .seq (.key "目标")) (.many .seq (.key "参数"))))))

def conditionTy (relevant : Ty) : Ty :=
  .pair .nat (.pair .nat (.pair (.key "阶段") relevant))

/-- 审阅端逐席调用，只读本席的投影。过去一行对应一条原始边，含边后条件和本次拒绝。
    保留没有拒绝的边，避免漏掉中途发生又撤回的实质变化。 -/
def policySchema (p : Nat) (k c : Ty) : Schema :=
  [⟨"m", .key "模组", [(p,.now)], []⟩,
   ⟨"当前条件", .pair .nat c, [(p,.now)], []⟩,
   ⟨"历史条件及拒绝", rowTy k c, [(p,.past)], []⟩]

def review (k c : Ty) : Formula :=
  ⟨"项目裁定.逐席重试", "选择", .pair .bit (.opt k), .bit,
    .call (formula k c).key
      (.pair (.pair (.eq (.field .now "m") (.key "模组" "WM")) (.field .now "当前条件"))
        (.pair (.var "选择") (.field .past "历史条件及拒绝")))⟩

def policy (k c : Ty) : Library := [review k c, formula k c]

end Rule.Retry
