# 旧 Python 正向引擎开发与复核

独立推演请从 [Lean 正式入口](../lean/README.md)开始。本页保留给既有 Python 调用方及整版回退演练。Python 的分句表按封存数学稿行号定位，当前稿与实装的对应见[验收总表](../lean/audit/algebra/release.md)。

从项目根目录使用 Python 3.12。以下最小例子从合法制作表展开三个首队长分支，随后在首次商议共同放弃并进入决战。第一个错误回答会结束本局。

```python
from forward.engine import enabled, initialize, observe, pick, replay, successors
from forward.values import H
from verification.inputs import example

data = example("FS", 1)
root = initialize(data)
assert len(list(successors(root))) == 3
choices = [pick(H, 0), pick(H, "一致放弃")]
waiting = replay(data, choices)
assert len(list(enabled(waiting))) == 36
final = replay(data, [*choices, pick(H, (("医生", "单"), "平民"))])
assert final.q.winner == {"J"}
assert observe(final, 0)[-1][1]["胜者"] == {"J"}
```

同一状态下只判一个输入可用 `label in enabled(state)`。J 放牌、HSA 孤守和 LL 的整组推理都有直接判定。使用 `next(successors(state))` 只取首个后继。完整域可能很大，调用方自行决定需要展开哪些分支。使用 `replay` 的显式模式时也要传入每个自动标签，包括选队长后推进到商议的那一步。

## 版本和条目

在根目录用 `python -B -m verification` 核对 docs/math 中 21 份文档的原始字节。基线见 verification/math-lock.json。发生漂移时先审阅差异，不能用重生成代替审阅。

`verification.catalog.constants()` 按原行号和固定式号关联常量与来源。运行时使用 forward/constants.json。K 与 R/I/E 首列为 constants.md 行号，手牌为 sources.md 行号，第二列始终为原 ID。对 `lookup("医院事故")`、`lookup("FS.E2")` 或来源 ID 取迭代结果可互查。跨域引用见 references，子句按“节/行号.子句号”列出。子句是检查条件分支的定位依据，一条子句内部仍须核对所有参数和真假分支。已核空的附加能力仅免去效果体，不能免去特性和引用检查。

## 验证与差异

独立期望从 coverage/inputs.md 和 questions.md 的对应推导及独立复算记录取得。先按配置、开关、轮日、阶段、段和提交序号对齐。按 F3 初值逐次应用映射覆盖，未写键保持，按 G4 逐条还原省略的自动边，不能跨提交合并。推演输入只含配置、合法选择和抽取，无法从推导确定的字段要报缺证。

verification.checks.compare 接受两组逐步记录，每行有式号、模式、控制方、商议集、完整域、标签、状态与日志变化、完整消息、各席投影和结果。初态编号 0。差异返回路径、步号、式号、字段、期望及实际值。audit 按独立清单检查缺项、程序符号、测试、共式及依赖传播。清单生成及小样本负测通过不代表所有分支已实现。

## F1–F3 的制作输入

参见 [九张制作表](../verification/inputs.py)。`forward.state.initialize(data)` 接受 pub、sec 两个映射，复制并冻结输入。pub 指定 m、seats、loops、days、talk、special、calendar，非 LL 还要给 d。日历以正整数日为键，值为公开名和说明。sec 指定 title、y、x、roster、roles、sources、origins、events、extras。用完整式号标识所选规则和事件，真实日历每项为事件式号、当事人（群众用版图名）、秘密说明。初区用名称，手下为 None。

roles 给转换前的固定名或表里二元组，模仿犯在名单内但不重复填写身份。sources 在同名槽有多种来源时指定卡到「(规则式号, 数量) 序列」的映射。唯一来源由贡献式还原，截顶保存全部贡献。extras 按需给 b 暴徒数、copy 复制对象、t 转换卡、added 条件追加、day 转校日、loop 神灵登场轮、territory 领地、limit 仙人限度、y2 备用 Y。开局不接受 LL 字母预填。

`forward.config.validate(data)` 成功返回 Config。失败抛出 Invalid，reason 与 field 只供内部调用者排错。例如 FS 的第二条 X 导致冲突，去掉 sec 则为缺输入。无效制作表不创建初态。

## F4、F8 调用边界

`forward.engine` 的 initialize、enabled、step、successors、replay、outcome 用于持有完整配置的内部推演。step 返回新状态及受众消息，successors 逐项给出标签、新状态和消息。replay 默认消费选择和抽取，自动执行 τ，等待新选择时返回。显式模式只按给定的完整标签前缀推进，非法后缀抛出 Illegal 并标明首个非法位置。outcome 依次返回要求、锁定和已兑现的结果。未知控制点或效果名抛出 Unimplemented，不能当作合法空效果。

玩家只接收 `observe(state, seat, length)` 的值，length 是内部调用者选择的历史前缀长度，省略取当前值。不要向席位传输完整状态、标签域、其他席的观察、日志长度或错误详情。

## G1–G4、G12 的写入边界

resolve 仅筛选冲突命题。可加请求保留重数。move_options 在提交前过滤同卡目的地，多个跟随目标交给主人公选。条目用 Request 和冻结批次表达效果，commit 负责计数、移动、生命、要求和槽的联合写入。实际死亡事件按卡生成一次。combine.step 处理提交标志、来源尾、完成后触发与步骤退出，随后段在结束要求或锁胜时截断。任务袋按到期键一次性取出，快照只保留跨轮项。

验证入口为 `python -B -m unittest tests.test_algebra tests.test_combine`。前者含 Q3 的 729 个相容性代入、G10 批次置换和资源竞争，后者用独立触发函数检查提交、内调、到期及中断。具体模组的触发是否齐全仍需独立核查。

## 从制作表到终局

在项目根目录运行以下示例。example 返回完整剧本，run_path 根据输入表的选择从同一制作表建立初态，逐步调用 enabled 与 step。两项均在验证目录，核心库不引用它们。

```powershell
python -B -c "from verification.inputs import run_path; s=run_path('FS',1); print(len(s.log), sorted(s.q.winner))"
python -B -m unittest tests.test_paths tests.test_interactions tests.test_modules tests.test_multiday
```

开放决战的 FS 例子输出三名主人公席位。每轮医生死亡，轮末公开其亲友身份并失败，第二轮开局获得一友好。决战四题答对则主人公胜。把开关改成 0 后两轮失败直接由剧作家胜。步骤数是当前执行记录长度，复核时仍须核对自动步骤的划分。

## 配置核对范围

|配置|可复现的路径和交互|
|---|---|
|FS|两种开关，首轮提前决战、三个 Y 与三个 X、医院事故、互杀与揭露|
|BTX|两种开关、首题错误、学校与都市同时生效、跨轮因果线|
|BTX+|两种开关、转换和复制顺序、前轮快照授牌、平民作答|
|MZ|两种开关、伪造与调用分离、附着覆盖|
|MC|两种开关、猎奇杀人中断和正常完成|
|HSA|两种开关、群众与密尸、远方附身、三日双当事人移动|
|WM|两种开关、拒绝、旧印、跳轮、首次发生|
|AHR|两种开关、表里身份、世界移动位、三个完成后代入|
|LL|六个私牌排列、B 锁胜、C 独胜与普通资格、密钥最后日|

tests/test_modules.py 对每一条 R/I/E 另有局部代入。遍历和命中入口不能证明所有分支完整，更不能替代独立的逐步预期。
