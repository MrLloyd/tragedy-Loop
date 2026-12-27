# 原生正向引擎核验记录

## WM 日末勘误

本次构建 [forward.exe](../.lake/build/bin/forward.exe) 为 137491968 字节，SHA-256 为 `88165639eb13ca57834af60e37dce03defe6fefa05df0613470033a8fc97cf7b`。原数学版本与新版本的差异摘要见 [wm-diff.json](wm-diff.json)。只修订计算条款 G9/108.2、WM/162.6 及[审阅依据](../../docs/math/coverage/audit.md#L36)。原 F9 批读取阶段入口的 EX，现由 [closeDay](../Model/Phases.lean) 在阶段 9 任意项结束后读取真实 EX 并按数据表提交请求。沿用军人保护、提前结束及轮末分流。旧 Python 与 HTML 保持原版本。主动升槽意义上限属于[有效对局计划](../../openspec/changes/unify-forward-rule-algebra/design.md)，不截断本程序的原始执行。

在 lean 目录用 `lake build` 和 `lake env lean --run tests/Dispatch.lean` 验证。局部构造覆盖 EX 3→4、军人有无保护、提前死亡、独立失败跳轮和检查值为 3。另用 `python -B tests/Isolated.py` 验证 21 局，`python -B tests/Compare.py` 独立复算 19 条路径共 1824 步。两份整场记录和 review.json 已随构建更新。局部测试不证明完整可达性。编号 WM/162.6 已登记阶段尾入口，轮末仍看 G11，直接声明 502 个，待核 741 项。三项全称命题仍缺，未切换正式入口。下文为此前版本的验收记录，计时和副本负测未在本次重做。

## 勘误前的构建

2026-12-26 在 Windows x64 核对，Lean 4.19.0，Lake 5.0.0-6caaee8。正式入口未切换。原生程序 [forward.exe](../.lake/build/bin/forward.exe) 为 137491456 字节，SHA-256 为 `9c7783c415db73dd52f9a24b9aa6c9b15b5227bb6f4554fefb69331bf429febc`。实际产物和命题摘要保存在 [review.json](review.json)，整场、复算和计时记录分别保留同一程序的 SHA-256。

## 来源与实现对应

- 根目录 `python -B -m verification` 通过 21 份数学文件，audit/baseline.py 核对 36 份输入。G6 禁止密谋的用户裁定及版本差异见 [勘误](g6.md)。未写入 facts。
- [预期清单](requirements.tsv) 中计算、常量、字段及引用共 2477 项。审阅表含 501 个直接声明、505 个字段、559 个静态特化和 [170 条细分条件](branches.tsv)。还需审阅 [742 项](gaps.tsv)。其中 667 项待逐分支核对，其余 75 项分为 14 项可达性与不变量、20 项类型与基础运算、19 项证明与示例、15 项记号与说明、7 项来源引注。分类未抵扣缺项。静态调用链不能代替运行见证。执行 `python -B audit/check.py --pending` 查看缺项，严格模式继续阻止切换。
- 干净隔离副本先重新构建、比对审阅记录。重复键、重复声明、交换绑定、未登记定义、同结果替身、缩小命题、占位公理、删除转换、自动环、空域、遗漏事件效果段和轮内返回终局共 12 项反例均被检出。负测不修改源工作树。

## 机器证明及边界

|检查对象|Lean 文件及代表定理|范围|
|---|---|---|
|初态、可达|Proof/State、Transition 的 initial_safe、initialize_iff、reach_replay_iff、replay_reach|有效制作唯一初态，可达当且仅当自身标签日志可从初态重放，长度逐边递增|
|进展与确定性|Engine、Transition、Progress 的 member_iff、allowed_iff、unique_edge、exclusive、terminal_no_edge、generated_progress|Descent 的 outside_progress 覆盖非轮内的非终局游标，答题需有未答题。Winners 的 ll_calendar_domain 和 ll_guess_progress 处理 C 推理。Domain 的 empty_iff_terminal、deadlock_iff_error 对任意状态成立。仍需排除其余可达点指令生成失败|
|事件进展|Domain 的 event_lookup、event_ready，Incidents 的 Joint.ready、Joint.eventFits、effect_ready、reachable_incident_progress|合法配置中，任意可达轮内栈顶为事件指令时必有合法边。证明为两个来源选择共同目的地，不改变运行时的选项。提交和死时后续有独立指令，不在该结论内|
|冻结提交与续帧|Submission 的 submit_progress_iff、submit_with_references、continuation_progress、continuation_descent|精确刻画提交有边的四个条件。三类续帧总能推进。实际续帧自动边严格下降的证明尚未覆盖内联的单个完成触发|
|状态保持|Preserve 的 balances_safe、commit_preserves_board，Rules 的 next_day_bound 等|成功结算保持盘面安全。Loop、Winners、References 分别处理轮末、胜者和日志引用。分量与缺口见 [F8 核对](invariants.md)|
|同批及观察|Observation 的 step_batch_perm、observe_prefix、observe_after_step，Permutation 的 panel_delta_perm|给定同一冻结批，同步置换请求和移动后的一致性。盘面有相同键值且仅换序时消息不变。定理对所有席位和日志长度成立，前提为相同冻结批。选参和消息生成点另作[受众核对](observation.md)。F5 采用完整日志，未作摘要替换|
|后继、自动补步|Page 的 page_exact、successors_exact，Transition 的 replay_complete，Progress 的三种续帧下降|分页对任意页与枚举切片相等。成功补步携带重放等式。Descent 的 outside_descent 已证明全部非轮内自动边下降。Commit 的 due_descent 处理阶段 9 前置之后有到期任务的步骤尾，executed_kill_requires_request 约束死亡触发。尚缺全部轮内自动边的下降证明|

[归纳反例](Induction.lean) 已证明现有 Inv 单独不能推出非终局可推进，也不能单独保证任意单步保持 Inv。两个反例均已证明不可达，详见 [F8 核对](invariants.md)。

[验收命题](Acceptance.lean) 独立重述已核结论，并按类型核对缺少的三条全称定理。只有 Reach 推出 Inv、非终局可推进、每条合法自动边降秩全部成立，才可通过这一关。程序遇到不降秩的自动边会返回错误，无法用这一行为推导无环。另有 G1 的通用优先级算子 resolve 仍只在局部检查中使用，运行中的具体条件另须逐个核对。

原生模型不导入验证用 Python。核验依赖 Lean 内核、固定工具链、编译和 JSON 传输。公理清单按声明传递核对，仅允许 propext、Quot.sound、Classical.choice。机器证明不判断中文规则是否被正确转写。

## 程序、独立复算及场景

[隔离记录](isolated.json)含 19 局、连续两日禁密和另制的三日转校生，21 局。仅复制可执行文件，测试驱动经标准输入输出交互，分步、重放与自动补步结果一致。核验器在进程外。

[独立复算记录](comparison.json)覆盖 17 条基础路径和 2 个对照结尾，共 1824 条边，其中 1494 条自动边。先运行全部输入并保留结果，再导入 verification.reference 的独立复算。比较初见、时点、控制、商议、完整域、输入、状态变化、记录追加、消息、席位投影和胜者。首队长和事件公告各做一次仅改消息的负测，每局均定位首差。记录以 0 为第一步。

- 放置域核对手牌组合与位置单射两个因子。消息的集合字段按键比较，保留重数，受众逐条核对。复算将失败、授牌、胜者等作为盘面键，程序用专用消息，同一步按内容合并比较，复原位置取独立复算盘。额外的 Prefix 测试直接比较原始观察，覆盖两条不同牌面的历史与截回。
- 比较双方的程序位置、确定性续帧展开、实体盘、牌去向及冻结位置、资格、锁、日程、快照和完成记录。库存缺项按稀疏表解释。内部缓存、重复存储的来源结构和指令闭包不作逐字节比较。旧 Python 运行 `python -B -m verification.scenarios` 的结果仅供归因，不计入新程序测试。旧 G6 仍会将禁密送入已用，19 局未用该牌，差异由两日新路径单验。
- [分支检查](invariants.md)在原有 21 局的非自动输入点分别改选一次，共 2842 次，追加核对 7584 步。放置只抽取首、中、末三项。此项检查盘面与控制不变量和自动推进，未做独立结果比对。
- [场景索引](scenarios.md)按数学稿 37 项、9 项补充及引擎规格 22 项分别定位。局部构造、合法历史及副本负测的结论不能外推为全配置定理。

各模组见[分项核对](modules.md)。本次调整前后，21 局的完整日志散列逐局相同。以下两项差异先在局部盘上复现，再用 [Prefix.event_prefix](../tests/Prefix.py) 从合法制作经标准输入出牌，核对分步与从头补步一致。原有整局集合未覆盖这些情况。在隔离副本中分别恢复旧候选集和旧公告判定后，三个合法前缀都能检出相应错误。

|数学条款|原行为与修正|回归证据|
|---|---|---|
|G8 第 87 行，MC.E6|已封锁区域再次公告时，旧判定将公告当作变化。改为逐边读取公开盘面差分及新增的主人公死亡或失败。首次封锁仍改变盘面，重复公告本身不算变化|[Dispatch.eventWitness](../tests/Dispatch.lean) 比较相同初盘下封锁集有无医院，均验证公告，并分别检查无现象。另从合法制作连续两日由医生、护士触发，109 步前缀核对四席观察|
|G8 第 87 行，MZ.E11、AHR.E7|旧版保留没有同区其他目标的杀人分支。按各分支首段的对象域筛选，后续段仍在执行时求域。全部无对象时取空段|[Segments](../tests/Segments.lean) 比较有同区他人、独处、全空三种构造。空想事件在独处时仍可选次元歪曲和遗失物。另用两个各 39 步的合法前缀逐项执行保留选项并拒绝无目标杀人|


## 性能与复跑

[计时记录](timing.json)含每局自动重放耗时、可执行文件大小、FS 首个放置后继 7 次中位数与 40320 个标签的完整枚举。每页 2048 项做并集比对。本次首项 0.389 毫秒，全量 297.494 毫秒。HSA 同区域双临时工孤守按共同目标分页，三日合法前缀核对 729 种候选中的 81 个后继。另构造 26 个目标的局部盘，首末页分别保留 50 个来源请求。耗时依机器负载变化。普通联合选择仍可能先构造全部组合。

先按 [引擎说明](../README.md) 设置 PATH，在 lean 目录运行以下命令。不要将 --record 用作跳过失败检查的手段。

```powershell
lake build
foreach ($n in "Types","Smoke","Recovery","Algebra","Batch","Frames","Actions","Page") {
  lake env lean "tests/$n.lean"
  if ($LASTEXITCODE) { throw $n }
}
foreach ($n in "Config","Engine","Friends","Segments","Modules","Boundaries","Classic","Dispatch","Invariants") {
  lake env lean --run "tests/$n.lean"
  if ($LASTEXITCODE) { throw $n }
}
lake env lean audit/Induction.lean
lake env lean --run tests/Invariants.lean alternatives
python -B audit/check.py
python -B audit/gaps.py
python -B tests/protocol.py
python -B tests/Prefix.py
python -B tests/Counterexamples.py
python -B tests/Compare.py
python -B tests/Isolated.py
python -B tests/Timing.py
python -B audit/negative.py
```

项目根目录 `.\openspec.cmd validate --all --strict` 通过 7 项。OpenSpec 只校验变更文档结构。独立的实现覆盖门槛 `python -B audit/check.py --strict` 尚未通过。
