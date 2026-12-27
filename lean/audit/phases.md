# 阶段和规则入口

所有行均从 [instruction](../Model/Engine.lean) 进入。选项、抽取与自动标签由 [Plan](../Model/Plan.lean) 的 Instruction 给出。阶段内从 [roundInstruction](../Model/Round.lean) 分派。表中名称可在对应模块搜索。局部测试直接构造冻结盘，不主张局部盘可从合法制作到达。

|原式与入口|计算定义|出口和核验|
|---|---|---|
|F1、F2、F9、D|[Config](../Model/Config.lean) 的 validate、allocation、switchOK|[九制作](../tests/Config.lean)，开关按配置核对|
|F3、F4、F8|[State](../Model/State.lean)、[Panel](../Model/Panel.lean)、step、observe|[前缀和分支](../tests/Engine.lean)，内部状态不可用作席位观察|
|G5 轮前|[Plan](../Model/Plan.lean) 的 discussionStart、distribute、discuss|H 选队长，J 定手下初区，LL 首轮抽取。提前放弃转决战准备|
|G5 轮初与阶段 1|[Opening](../Model/Opening.lean) 的 restore、openingForced、openingMenu、appear|恢复当轮资源，轮初完成进入登场、日初和放置。WM 感应见 actionInstruction|
|G6 阶段 2 至 4|[Actions](../Model/Actions.lean) 的 placing、placed、revealCards、axes、cultChoices、counters、collectCards|手牌集合与落点单射取积，暗置保留当时合法位置，明置后移动、增减、回收。[21 种行动牌](../tests/Actions.lean)|
|G1 至 G4、G10、G12|[Algebra](../Model/Algebra.lean)、[Batch](../Model/Batch.lean)、[Frames](../Model/Frames.lean)、[Joint](../Model/Joint.lean)、[Control](../Model/Control.lean)|冻结来源、提交、死时触发、尾帧和到期。共式独处由 [Solitude](../Model/Solitude.lean) 绑定。resolve 是局部核验算子，具体规则的优先条件目前在各自函数中执行|
|G7 阶段 5、6|[Phases](../Model/Phases.lean) 的 forcedParts、[Optional](../Model/Optional.lean) 的 ordinary、optionalInstruction|J 或队长选择，步骤尾返回重新求域。选择结束才进入下一阶段|
|K1 至 K4、G7|[Friendly](../Model/Friendly.lean) 的 parameters、friendly、friendlyPart 和 [FriendFlow](../Model/FriendFlow.lean) 的 refusal、accepted、completedUse|[角色逐项测试](../tests/Friends.lean)。声明、拒绝、沟通、内调与完成界限分别处理|
|G8 阶段 7|[Incidents](../Model/Incidents.lean) 的 hit、occurrence、segments、eventPart 和 [EventFlow](../Model/EventFlow.lean)|未发生、效果、事件尾。AI 按公开名执行调用。93 项事件对应 48 个事件名。编译时穷举事件和效果段。[Segments](../tests/Segments.lean) 检查嵌套候选和移动，[Dispatch](../tests/Dispatch.lean) 检查重复封锁与无现象，[Incidents 证明](../Proof/Incidents.lean) 排除事件指令无合法边|
|G9 阶段 8、9|[Phases](../Model/Phases.lean) 的 phaseInstruction、cursed、detach、nextDay|交替，锁胜，HSA 取下或 AHR 日槽，强制、任意，次日或轮末。结束要求可提前越过后续阶段|
|G9、G11 轮末|[Ending](../Model/Ending.lean) 的 fails、loopEnd、branch、endingInstruction|先失败检查和可选取舍，再保存 prev，胜利优先，WM 加查余轮，LL 锁资格后 C 先答|
|K5、Q1 决战|prepare、questionKeys、correct、judgment、finish|恢复全部制作卡。清空临时限制与任务，保留牌区、字母、原领地和 EX 库存。错答、无题或答完进入终局|
|F4、F5、F8 重放|replay、[expand](../Model/Automatic.lean)|完整历史，未替换为摘要。成功的补步结果携带重放等式和输入等式，自动秩不下降会报错|

[配置补充代入](../tests/Modules.lean) 包含 WM 首发史和余轮、HSA 群众、AHR 世界移动次数、MZ 伪造、BTX+ 转换和 LL 锁胜。完整 19 条路径见 [Routes](../tests/Routes.py) 和 [独立比较](../tests/Compare.py)。各路径使用同一进程接口。选择域比对使用无序集合和基数，放置域逐项比较两个有限因子。保留空输出自动边，逐步检查四席初见、公开和秘密消息、商议权、状态及记录差分，内部表示对照和限制见[独立核对记录](results.md)。逐键审阅范围以 [bindings](bindings.tsv)、[字段](projections.tsv)、[特化](instances.tsv)及[分支](branches.tsv)为准。
