# ADR-006 用同一份 Lean 定义推演与证明

2026-12-25 提出，2026-12-26 按 [ADR-007](007-rule-algebra.md) 实施。关联 [make-forward-model-executable](../../../openspec/changes/make-forward-model-executable/proposal.md)。

## 背景与约束

[ADR-002](002-math-layers.md) 规定共享对象、历史和观察语义。[ADR-003](003-forward-kernel.md) 的 Python 执行层与数学稿分别维护。人工论证和路径比对无法防止执行入口单独漂移。

## 备选方案与取舍

保留双实现需要持续证明等价。由文稿生成执行代码还需核验转换器及中间表达。直接编译可计算的 Lean 声明能使证明和运行共用一个定义，代价是引入工具链、终止性证明和协议核验。静态数据可由已锁来源提取，逐字段核对。

## 决定与理由

独立正向推演采用 [Lean 正式入口](../../../lean/README.md)。保留 ADR-003 供原 Python 调用方使用。按 ADR-002 保留职责划分。模型无 I/O，证明与命令行单向依赖模型。保留完整历史、按需分支和逐席投影。程序拒绝未接入操作，禁止调用旧引擎兜底。

### 历史候选的轮内控制与错误边界

本节记录迁移前的设计。正式版以 [Round.program](../../../lean/Rules/Round.lean) 和 [可达证明](../../../lean/audit/algebra/acceptance-reach.md) 为准。

轮内续栈采用 [Program 和 Frame](../../../lean/Model/Frames.lean) 的和类型，事件使用带首段的执行计划。原先的字符串指令需要运行时再解释段名和参数，漏分支要到具体推演时才能发现。改为编译期检查分派穷尽性，协议适配器只负责显示。历史记录与写入载荷仍使用 Job。

[Live](../../../lean/Model/Plan.lean) 要求成功构造的轮内指令有非终局证明。选择、放置和定长笛卡尔积枚举各自携带非空依据。运行和证明均使用 [instruction](../../../lean/Model/Engine.lean)，从合法初态按成功边归纳定义可达性。生成指令报错仍是待排除的失败，不能视为终局或跳步。具体结论见 [F8 核对](../../../lean/audit/invariants.md)。

## 影响及验证方式

[验收记录](../../../lean/audit/algebra/release.md)覆盖全量切换。[ADR-004](004-test-page.md) 的离线测试台和 [ADR-005](005-seat-room.md) 的分席服务继续使用旧 Python。未迁移求解器。切换须同时通过来源与绑定审查、全称定理检查、隔离构建和独立逐步复算。信任边界包含 Lean 内核、编译器、运行库、协议和系统。规则解释需另行审阅。

[ADR-007](007-rule-algebra.md) 进一步要求规则本体是可展开的封闭数据，收紧以上候选中函数值指令和 Job 写盘的边界。原始单步的三项全称义务和新增长程终止要求分别验收。
