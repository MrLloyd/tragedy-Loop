# 完整增量求解验收

**本次为源码候选，正式启动器尚未启用该构建。** 对应[实施提案](../../../../openspec/changes/implement-joint-incremental-frontier/proposal.md)和[进度](../../../../openspec/changes/implement-joint-incremental-frontier/tasks.md)。本次候选的 SHA-256 为 `0c704d97332421cb42aca0530224346667a3beefcd641023ac3881f460ff9744`。

## 具体变化

例如，两条历史都能解释当前盘面，角色在其中一条用过轮限能力，在另一条上还可以用。现在程序将两条历史连同各自的轮限、待登记能力和未试分支一起保存。收到新消息后，从保存的进度分别核对它们。已经做过的开局、判定下一步和推进动作都不用重做。某条分支此前还没算到的部分，即使属于过去的回合，也可能第一次算到。

- 正常追加会继承整棵已生成的树、未处理分支及下一个全域地址。三席必须在同一步同时符合授权观察与选择组。某条历史恰好跨过消息截点时，沿该路径找更早可用起点，保留已算进度。
- 新版撤下旧输出，逐条核实后按键发布。每项优先工作处理一个原始写法的全部已存路径。单席示例的三批键数由 1、0、1 变成 1、1、0。第二批已经核实同键，第三批不会重发。学校密谋增加的另一组样例仍是 1、0、1。空批不代表无解。
- 快速页可能停在第一处精确匹配，余下的静默后继或未选标签仍有完整页可访问。持续给**同一目标**额度时，任一有限证人最终能被发现。这个结论没有耗时上界。每次仍会读旧记录、检查匹配、扫描保存状态和队列，内存会随历史增长。单席三行示例的进程峰值为 42,336,256 字节。未测得适用于所有剧本的节省比例。

## 分层核对

依[架构 02、05、09](../../../../docs/architecture/README.md)及 ADR-002、006、007、017、019，沿用同一联合求解入口和原始解定义。未更改正向规则、授权观察、游戏键、决策器、UI、运行适配和事实库。正式程序仅依赖 Calculus、Space、Finite、Rules 与 Protagonist。验收脚本从外部传入制作和标签作独立复算，业务入口没有这些字段。

|检查|证据与结果|
|---|---|
|编码前审查|[原定义及核签](../../../../docs/inverse/joint-frontier.md)、[独立推导](../../../../docs/inverse/joint-frontier-derivation.md)、[反例](../../../../docs/inverse/joint-frontier-counterexamples.md)、[逐行适用域](../../../../docs/inverse/joint-frontier-cuts.md)。|
|全称证明与真实入口|[实参清单](calls.md)、[105 项公理记录](proofs.json)及[实现复审](implementation-review.md)。对具体保存状态给出双向还原，另对任意连续非 open 请求证明已算工作不会再次未中。|
|切点|[24 条实际路径](cuts.md)，468 对边界，四种权限共 1,872 项，含错位和同边回退专项。|
|历史和键|[独立构建记录](isolated.json)、[逐例结果](history.txt)及[验收源码](../HistoryCases.lean)。九配置各三种单席和明示三席，每项两种原始写法。四步或五步以内，每条路径、完整后盘和键双向核对。另测 FS 第 90 至 92 步同键异耗、医生与事件、越界和同目标。原始边穷举只在所列有界域进行。|
|会话和地址|[原进程协议记录](protocol.json)，含临查、记录、重开、越权、三席重组、原子发布中途补齐、分片一致性。另用[跨来源驱动](depth.py)固定单个写法，测试[提示到结构再到完整页](depth.json)。真实链的页号和选取顺序另由探针检查。|
|调用和故障|[实际调用记录](trace.md)。40 条链共 228 批。112 批 append 和 76 批 more 中，旧根重算、已完成前缀再求值、旧边重放、全域地址重置各零次。88 次在已有前缀首次求值。四项故障注入均保持回复相同且被识别。LL、MC、MZ 的 12 条短链没有命中共同切点，其切点适用性另由路径矩阵核对。|
|失败与时间|[故障注入](../FailureCheck.lean)在隔离目录原生构建，确认旧版本、进度和后续回复与正常分支一致。Lean 4.19 解释器无法加载依赖类型匹配的私有声明，[构建脚本](../clean.py)在正式程序固定后单独编译该验收。正式求解及启动器不设时间上限。[外部截止试验](trace.md)只报告中止。|

## 发布决定

[正式发布检查](../release.py)未通过。当前工作树 426 份正向文件中有 307 份与封存字节不符，首个为 AlgebraBranches.lean。逐份核实只有 CRLF 与 LF 差别。[隔离驱动](isolated.py)仅在临时副本中恢复这些文件的换行，逐个验证原清单摘要，再从空目录构建。复建正向程序与正式基准 `931c8fd1…bf5fe` 相同。未改工作树中的正向文件。

[正式验收记录](../clean.json)、[证明记录](../proofs.json)和[发布清单](../release.json)仍对应此前的 `7c9b2169…95be28`。直接验旧记录得到“联合源码未全量复核”，正式基准中的对照程序也与当前构建不同。第六步的[历史门槛](../history_gate.py)还要求同机、同请求、逐批键完全一致。本机与[基线](../history-before.json)的处理器标识不同，候选的同键首次发布时间也发生了变化。未篡改历史基线、放宽该门槛或签发新清单。针对本次示例，协议和启动复验已用确切的新批次顺序及重开结果作断言。

本次证据只覆盖这项变更。正式重新发布仍需与候选程序一致的完整正式验收及同机基准，并处理原逐批门槛与新调度之间的差异。当前启动器实测以“入口摘要不符”拒绝该构建。缺清单、缺程序、异版和明示停用四项拒绝试验通过。

## 复算

Windows x64，Python 3.12，Lean 4.19.0 的 lean、lake、leanc 在 PATH 中。在 lean 目录逐条运行，任一失败即停止。调用记录由[轨迹复算说明](trace.md)单独生成，使用尚不存在的输出路径。最后一项只读核对本目录现有记录与构建，不签发清单。

~~~powershell
lake -f protagonist.toml build protagonist continuationCases
lake build forward
python -B -X utf8 audit/joint/frontier/proofs.py
python -B -X utf8 audit/joint/frontier/cut_cases.py
python -B -X utf8 audit/joint/frontier/depth.py
python -B -X utf8 audit/joint/frontier/sessions.py
python -B -X utf8 audit/joint/frontier/isolated.py
python -B -X utf8 audit/joint/frontier/verify.py
~~~
