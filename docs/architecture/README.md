# 惨剧轮回辅助决策器架构

依据 [arc42](https://arc42.org/) 整理的中文工作稿。保留 [官方英文原版及写作说明](arc42.zip)。已采纳的架构决策见第 09 节，第 02 节的架构约束与验收要求适用于所有变更。

## 01 目标与利益相关者
帮助玩家根据已掌握的对局信息判断下一步行动。[席位决策提案](../../openspec/changes/support-seat-decisions/proposal.md)面向剧作家和主人公，目标是在需要选择时给出可直接执行的建议。

## 02 约束
本地开发，无需 Git。只读使用 [事实库](../../facts/README.md)，遵循[来源约定](../../facts/canonical/source-policy.md)。

### 架构约束与验收

1. 动手前依据第 05 节明确任务归属、输入输出和允许的依赖。区分正向引擎、求解器、决策器，分别核对正向引擎和求解器的数学层与代码实现层。区分目标架构和已实现能力。
2. 涉及规则或求解语义时，先核对来源和数学定义，再逐项对齐实现。定义有缺口时先处理数学层及受影响的证明，不得用旧实现反推规则，不得用工程代码补写语义。共享定义变动须检查两个模块。
3. 决策器依据授权观察和求解结果评估行动。UI 只采集输入、展示输出。UI 与运行适配层均不得自行推导游戏规则、合法性、状态转移、求解结果或决策。
4. 每次优化代码前，必须先写明原始数学定义、适用域、观察权限和输出含义，完成对所有适用输入的双向等价证明并独立审查，之后才能开始修改优化代码。明确给定的游戏规则作为前提，证明对象是优化是否保持这些规则定义的结果。若改变表示或判同，须说明新旧结果的投影与还原关系。保留原始定义，不得只与上一次优化比较。
5. 启用解空间优化前，还必须核验 Lean 全称等价定理、假设在调用点成立、定理对应实际执行入口及独立反例审查。性能数据、样例或有限差分不能代替证明。
6. 交付前按第 05 节复查实际改动的职责、数据来源和依赖方向。功能测试通过不能替代分层验收。主 Agent 汇报核对结果及仍存在的偏差。

## 03 系统上下文
玩家提供对局观察，事实库提供规则。决策器在轮到受辅助方选择时给出具体行动和必要参数。解释可省略，包括理由和所依赖的假设。

## 04 解决方案策略
建议先验证小规模已知案例，再根据候选局面数量和响应时间选择推理算法。

## 05 模块与职责
目标架构包含三个业务模块。正向规则引擎与求解器共享游戏状态、行动、历史和观察的数学定义，按 ADR-002 各自分为数学层和代码实现层。决策器使用授权信息评估行动，其内部设计待定。

| 模块 | 职责与输出 | 当前状态 |
|---|---|---|
| 正向规则引擎 | 从完整配置和输入生成合法历史、逐席观察与结算结果 | [正式入口](../../lean/AlgebraMain.lean)已接入测试 UI |
| 求解器 | 根据授权观察历史查询相容的联合解空间 | [六阶段联合查询与续算](../../lean/Protagonist/README.md)已实现。由正常首盘至决战入口或直接终局，单次返回已证实片段。未接入分席服务 |
| 决策器 | 基于授权观察和求解结果评估行动，输出具体选择和必要参数，可省略解释 | [席位决策规格](../../openspec/changes/support-seat-decisions/specs/seat-decisions/spec.md)描述目标，尚未实施 |

### 正向规则引擎与求解器的分层

| 模块 | 数学层 | 代码实现层 |
|---|---|---|
| 正向规则引擎 | [定义合法行动、状态转移和结算结果](../math/README.md) | [按数学定义执行规则并推进对局](../../lean/Rules/Round.lean) |
| 求解器 | [原始解空间](../inverse/solution-space.md)、[授权与投影](../inverse/joint-proof.md)、[制作与容量](../inverse/joint-casting.md)、[阶段关系](../inverse/joint-stages.md) | [协议](../../lean/Protagonist/Protocol.lean)、[制作](../../lean/Protagonist/Casting.lean)、[传播](../../lean/Protagonist/Propagation.lean)、[逐边核验](../../lean/Protagonist/Search.lean)、[调度](../../lean/Protagonist/Schedule.lean)及[等价定理](../../lean/Protagonist/Equivalence.lean) |

### 主人公联合求解器

按 ADR-017 只维护一个求解器。[源码和启动器](../../lean/Protagonist/)统一放在 `lean/Protagonist`，[验收](../../lean/audit/joint/)放在 `lean/audit/joint`，[数学定义与证明](../inverse/)放在 `docs/inverse`。[Lake 配置](../../lean/protagonist.toml)在 Lean 项目根目录指定主模块 `Protagonist.Main`。

**现有实现**　[联合入口](../../lean/Protagonist/Main.lean)只接收单席或明示授权的三席完整观察与查询控制。制作分支跨日、跨轮共享，候选必须由同一制作和同一条合法路径解释所有授权列。正向保留九阶段。现行六阶段搜索将②③纳入④，⑧归正常出口。追加观察后，[调度器](../../lean/Protagonist/Schedule.lean)在当前源码中继承同一会话的完整节点、未决兄弟和全域游标，优先续算旧命中所属写法。切点、全域公平性及发布状态见[增量求解验收](../../lean/audit/joint/frontier/README.md)。程序只依赖求解器自身及正式 Calculus、Space、Finite、Rules。测试、资料快照和 UI 不进入程序。见[调用前提与构建验收](../../lean/audit/joint/verification.md)。

**数学层的查询时点**　按[完整历史提案](../../openspec/changes/prove-joint-full-history-increment/proposal.md)保留每个剧本的全部相容合法历史。④实移后的查询按后续[阶段边界提案](../../openspec/changes/prove-joint-stage-boundaries/design.md)处理。下表描述[数学模型](../inverse/joint-increment-boundaries.md)的正常查询时点，现行程序尚未实现这套自动调度。

| 实际抵达的阶段 | 何时查询 |
|---|---|
| 首盘、轮初、①、② | 首盘和轮初完整发布后、①结束后、②整批暗置发布后且③首牌前分别查询 |
| ③、④ | ③逐牌记录，按需临查。④在从者选择前先结清并发布其他实移，在该次完整发布后正常查询，④结束再查 |
| ⑤、⑥ | ⑤结束查询。⑥每次友好结算或拒绝及其反馈后查询，重试前纳入拒绝引起的变化 |
| ⑦、⑧ | 有预定时先查发生判定及同期变化，发生后再查效果与后续收束。空日不另查事件。⑧只记录实际交替，随下一段核对 |
| ⑨、轮末、中断和终局 | 按实际出口汇总，跳过的阶段不补造。止于首次决战入口或直接终局 |

阶段内收到能区分历史的新信息或主人公主动请求时可临查。临查不替换递推起点，也不永久排除历史。正常查询要从该起点递推，必须对每一条目标相容历史都能找到一个整步切点，使该历史截至该切点的全部授权观察与旧记录一致。不同历史可以使用不同的切点，同一历史的各授权席位消息列与选择组必须共用同一个切点。若无法证明这一条件，则从更早已证起点或[原始定义](../inverse/solution-space.md)核对。有限命中片段不能代替全部相容历史。见[等价证明](../inverse/joint-increment.md)和[独立审查](../inverse/joint-increment-review.md)。

**第五层规则剪枝**　[数学证明](../inverse/joint-rule-pruning.md)按九配置的[逐键规则表](../inverse/rule-coverage.md)反查授权反馈，保留每个合法写法的全部相容历史。[交叉审查](../inverse/joint-rule-review.md)覆盖 17 个场景。该结论只适用于当前正向定义和整步发布约定。未修改执行入口或启用优化，启用前仍须满足第 02 节。

**正向发布与选择顺序**　依 [ADR-019](decisions/019-choice-order.md)，④非从者实移先发布，⑤⑦遇到多选跟随也先发布实移，跟随使用冻结资格。逐席消息与授权选择组共同参与匹配。选择组独立于[公开结果分组](../../openspec/changes/fix-public-resolution-reports/proposal.md)。旧合并发布记录不能截出中间观察。这些变更不启用递推优化。

[正向数学层](../math/README.md)沿用 ADR-002。正向关系从给定配置生成带标签的历史，求解器可用同一历史与逐席投影定义相容性。独立推演由 [Lean 入口](../../lean/README.md)装配封闭的带类型规则表达，求值与证明使用同一单步定义。见[实装验收](../../lean/audit/algebra/release.md)。旧 Python 规则仅用于隔离复验。参见[旧版边界](legacy.md)和[数学证明索引](../../lean/audit/algebra/proofs.md)。

### 测试 UI

[测试 UI 源文件清单](../../test-ui/README.md)独立于三个业务模块。UI 和运行适配均不得自行计算规则、求解或决策。页面保存表单草稿、当前选择和返回的视图，只提交输入并显示结果。引擎可脱离浏览器运行。

| 层次 | 文件 | 职责 |
|---|---|---|
| 测试 UI | `test-ui/index.html`、`editor.js`、`room.js` | 盘面、表单、请求和响应展示 |
| 运行适配 | `preview/adapter.py`、`solo.py`、`native.py`、`room.py` | 会话、撤回、草稿建议、样例、分席授权及视图投影 |
| 正向引擎 | [Lean 正式模型](../../lean/README.md) | 校验制作、枚举合法行动、推进状态与结算 |
| 构建与验收 | `preview/build.py`、`check.cjs`、`check-room.cjs` | 打包本机服务和正式程序、验证两个入口 |

## 06 运行过程

测试页把选择作为 JSON 请求提交。单机页通过回环地址 /solo 调用适配层，分席页通过主持端 /seat 提交。适配层调用引擎后返回视图或错误。查看选项和编辑草稿不推进对局。
求解器独立接收授权记录并更新候选。空片段仍可继续，只有全域矛盾证据才提示无解。后续决策器在受辅助方需要选择时给出行动及必要参数，关闭解释时仍须能直接执行。

正向数学推演从锁定完整配置开始，经[开局与九阶段](../math/forward/flow.md)、[同时结算](../math/forward/algebra.md)、轮末及终局。八种配置各用同一公开开关，LL 走专属流程。普通答题取制作名单，远方诅咒在取下段回库存，同批对同一角色的直接移位须指定同一目的地。

## 07 部署
独立正向引擎使用 Windows x64 本地 Lean 4.19.0 构建的 forward.exe。单机与分席服务通过 Python 3.12 标准库启动独立的正式进程。按需生成后继，历史保存在内存。联合求解单独构建 protagonist.exe，由[启动器](../../lean/Protagonist/run_protagonist.py)核对发布标记与摘要。重启后只用授权历史重开，故障停用。

## 08 跨模块约定
同名身份和事件按模组区分。建议区分已确认事实、玩家假设和推断结果，并为规则保留出处。

剧作家决策器严格遵守[本人信息权限](decisions/018-seat-decision-visibility.md)。单机和[分席房间](decisions/005-seat-room.md)均只使用规则、本人制作表、截至选择时的公开信息及本人可见的跨轮回记录。生成候选前即隔离全局历史和他席私信。回放不得使用后来获知的信息。

按[共享对象](../math/foundation/config.md)区分卡实例、制作身份和当前身份。按[状态与观察](../math/foundation/state.md)区分合法输入、观察增量及商议权。推断侧的产品权限不能反写成正向规则的公开消息。项目裁定单列在[证据索引](../math/coverage/index.md)中。

## 09 架构决策
按 [ADR 模板](decisions/template.md) 新建编号文档，关联对应 OpenSpec 变更。

- 已采纳 [ADR-002 正向规则引擎与求解器的分层及共享数学基础](decisions/002-math-layers.md)
- 已实施 [ADR-003 正向规则引擎的算子与执行边界](decisions/003-forward-kernel.md)
- 已实施 [ADR-004 测试界面与引擎分离](decisions/004-test-page.md)
- 已实施 [ADR-005 多人测试的信任边界](decisions/005-seat-room.md)

- 已实施 [ADR-006 用同一份 Lean 定义推演与证明](decisions/006-executable-model.md)
- 已实施 [ADR-007 用封闭规则表达统一执行与证明](decisions/007-rule-algebra.md)

- 已实施 [ADR-008 测试 UI 统一使用正式数学模型](decisions/008-lean-test-ui.md)
- 已实施 [ADR-009 分席观察与历史运行隔离](decisions/009-seat-status.md)
- 已实施 [ADR-017 联合制作与各时点约束](decisions/017-joint-protagonist-solving.md)，见[发布清单](../../lean/audit/joint/release.json)。
- 已采纳 [ADR-018 剧作家决策只使用本人可见信息](decisions/018-seat-decision-visibility.md)，决策器待实施。
- 已采纳 [ADR-019 保留授权选择的先后关系与同时关系](decisions/019-choice-order.md)。
- 提议中 [ADR-020 联合求解中区分搜索进度和条件性排除](decisions/020-joint-propagation-scope.md)。已在[工作树中验证部分路径](../../lean/audit/joint/propagation/Calls.md)，尚未验收或启用。

## 10 质量场景
固定策略配置、预算和随机种子。剧作家可见记录与制作表相同、仅主人公私信不同时，候选、评分、排序、建议及可选解释必须一致。主人公公开记录与商议权限相同、仅隐藏身份不同时，同样检查决策一致性。

[场景核对](../math/coverage/scenarios.md)列出正向层的观察、中断与终止性检查。[复算输入](../math/coverage/inputs.md)与[作者推导](../math/coverage/traces.md)分存。[独立复算](../math/coverage/comparison.md)隔离作者推导、规则原文和预期输出，覆盖 17 条整场路径及 37 个场景。[全域证明](../math/coverage/closure.md)按分量及控制时点核对其余合法前缀。

## 11 风险与技术债
规则来源存在空白，缺少证据时应标记未知。候选组合可能过多，需以实际剧本测量。

[交互审计](../math/coverage/audit.md)保留三个裁定的可达前缀。若改动制作、登场、同批移动或附身结算，需核查这些前缀和相应证明。数学层结论限于已核版本和项目裁定，运行时实现仍需另验。

## 12 术语
沿用 [事实库术语](../../facts/CONTEXT.md)。候选局面指与当前已知信息和规则相容的一种可能状态。
