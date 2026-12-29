# 第六步的改动前基线

依据 [arc42 §02、05、09](../../../docs/architecture/README.md)、[本次设计](../../../openspec/changes/implement-joint-rule-pruning/design.md)。只维护 ADR-017 的一个入口。本页说明实施前的状态，源码摘要和实测值见 [原始数据](history-before.json)。

|层与调用|改动前证据|需补的验证|
|---|---|---|
|ADR-002、006、007 正向|Flow.beginGame、Round.program、Machine.normalize/execute、Protocol.first 与 choiceGroups 共用正式规则及整步日志|ADR-019 后有 24 个 Rules 文件内容与旧正向清单不同。首次 Lake 构建 Event 第 34 行无法解析 Round.closeMovement，补 import Rules.Placement，仅恢复模块依赖。须以当前源码实测，旧表达图、stage_index、forward.exe 和旧摘要不足为凭|
|ADR-009、019 受众|Input.intake 按本人或明确授权三席判读、逐列投影选择重数，extendsOld 检查逐列前缀。按数组位置推席，无凭据拒绝错位。无手牌一律越界|正式协议标明三席顺序，处理初见空串、拒绝缺组与错组，不能以未抽字母判冲突，拒绝不改变状态|
|数学与判同|[原定义](../../../docs/inverse/solution-space.md)依合法原串和有限原始步。旧 Original、search_iff、union_iff、run_union_iff 在 Interpretation 的制作、私人文字、放置和编写前提下给出按键存在性|补原串、标签全历史、全部停点与未决覆盖，输出才归空两种秘密文字|
|ADR-017 制作与展开|Matching、Casting、Support.restrictSlots 用授权首盘生成制作族。Search.search 先 exactView 即停，firstHit 只交一个状态。Stage 的来源、事件排序不删值|空首盘不适用旧制作覆盖。联立同一路径，收集全部命中及静默尾，来源未定保留整支，证明反查不误删|
|调度|Schedule.one 按首层与对角地址查制作。run 按键保存一个状态，append 先试旧命中再从根扫。无独立临查|将见证与已发键分开，保留公平未决空间，重新核验切点，临查不得污染正常前沿|
|协议与发布|Main → Protocol → Schedule → Protagonist 与 Calculus、Space、Finite、Rules。Python 仅验摘要启动，无 UI、测试、主持制作或决策器输入|原联合清单启用为 false，原程序 5e996f17…，正向 002e9199…，均不代表当前源码。独立复验定理、实际构建与失配拒绝后再决定发布|

在 Windows 10 x64、i5-10600KF、仓库 Lean 4.19.0 上，以 `lake -f protagonist.toml build protagonist jointBench` 构建，未更改联合源码。使用 [计时器](history_cost.py) 运行 [单席三行输入](example.jsonl)，每次 work=1。首项含进程启动，下一项从上一答复收到算起。单次样本与构建并行，首项约 6107 ms，追加 897 ms 无键，再续算 5389 ms 恢复一键，峰值 39,530,496 字节。另取 [bench.py](bench.py) 的“第二日放密”，same 与 spent 两根到 90 边，用同一三席目标查后两步，on 实走 13 边，7 条声明。基线没有通用失败前缀计数，按这个有界域的完整正向分支数另比较避免的展开，不把首命中短路等同于矛盾。原始摘要和数据随验收保留，不另存可执行版本。
