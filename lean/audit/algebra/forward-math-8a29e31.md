# 四席正向引擎独立数学复验 · 8a29e31

**结论**　发现一处 F2 混合错误诊断顺序差异和一处终止定理注释过宽。所查进展、自动下降、有效终止声明没有把原始可达缩成有效可达，未找到推翻这些声明的反例。两处发现均保留原状，供维护者处理。

本次只静读当前工作树。8a29e31 是任务指定基线，Git 所有权检查失败，未核实 HEAD。下文“Lean 定理”指实际声明和证明源码，未重新编译或验公理。“推论”表示由声明另行推得。“转写”表示中文条款和表达的人工作业。按[架构第 02、05、09 节](../../../docs/architecture/README.md)及 ADR-002、006、007、009、019，范围从完整制作和标签到正向状态、逐席消息与有效域。未改变共享定义或依赖。

## 发现与复现

### 1　低严重度 · 同时越界和缺字段时首个诊断不同 · 待处理

[F2 第 16 行](../../../docs/math/foundation/config.md#L16)规定范围先于缺字段。取 [FS 首个请求](../../tests/FS.jsonl#L1)，把 config.seats 改为 3 并删除 config.title，其他字段不动。按 F2 应报“范围外”。

静态追踪 [Driver 94–99](../../Rules/Driver.lean#L94) 的 validate 或 initialize，经 [Casting 95–98](../../Rules/Casting.lean#L95) 先解码。[CastingWire 6–11、54–57](../../Rules/CastingWire.lean#L54) 的必填键循环在 title 返回“缺输入 title”，尚未执行 [scopeOK 18–19](../../Rules/CastingConditions.lean#L18)。只改席数则能进入[范围检查](../../Rules/Casting.lean#L27)。影响是多错输入的纠错顺序，两者都拒绝启动。若将缺键对象明确排除在 F2 诊断约定之外，则需说明协议边界。成功等价定理不约束错误字符串。未实跑该输入。

### 2　低严重度 · 首次终局后的序列约束 · 注释待澄清

[Termination 31–38、87–96](../../Rules/Termination.lean#L31) 注释称首个终局后取值不受约束。结论确实只约束到首次终局，但前提 maximal 对**所有**自然数 i 生效。取任一抵达终局的有效路径，随后填入一个有有效后继的首队长状态，再重复该状态。按[整步追加](../../Space/SafetyExact.lean#L116)，自环不可能成功，故这个填法违反前提。此为注释的逻辑反例，定理本身成立。

推论：有限极大路径可在末态常值延拓，那里无边，故满足后续所有蕴含。无限有效路径已被排除。这样仍覆盖 F8 要求的每条极大路径。起点已终局时允许 n=0。

## 量词与证据

[证明索引](proofs.md)与 [Evidence 20–34](Evidence.lean#L20) 区分 34 个定理和 9 个执行声明。[程序入口](../../AlgebraMain.lean#L3)传入 [Round 27–42](../../Rules/Round.lean#L27) 的 program、extra、policy。以下按问题追踪，未逐个复验清单摘要。

### F2 与九模组

- **Lean 定理**　[Installed 9–16](../../Rules/Installed.lean#L9) 对任意 JSON 将成功初态存在性双向化为存在解码成功且 Valid 的行。[Initialize 54–73](../../Rules/Initialize.lean#L54) 和 [PrefixLaws 65–72](../../Rules/PrefixLaws.lean#L65) 连接解析、首队长、空日志、Inv 和初态唯一性。唯一性固定同一输入，不比较两份不同编码。
- **转写边界**　[Valid 56–81、112–114](../../Rules/Casting.lean#L79) 取行类型兼容及同一个 F2.Valid 查询返回无问题，未定参数取空。双向式有实际内容，排除了验证与初始化脱节，但不能独立发现同一表达漏写某条槽位限制，也不能推出每个模组都有合法实例。
- [F1、F2](../../../docs/math/foundation/config.md#L5) 对照 [Constants 19–20](../../Rules/Constants.lean#L19) 和 [CastingConditions 18–32](../../Rules/CastingConditions.lean#L18)。FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL 共九键，四席、特规空串。FS 一副线，其余两条且不重复。前八配置 d 和 talk 取 0 或 1，LL 要求 talk=0 且不提供 d。按 [CastingWire 65](../../Rules/CastingWire.lean#L65)，LL 显式 d=null 仍算提供。BTX 与 BTX+ 分键。
- **有限检查**　用 Python 读取 [configs.json](../../tests/configs.json) 的 m、seats、talk、d、x。九键各一份，均四席、talk=0，前八 d=1，LL 缺 d，副线数符合。未验证这些行解析成功，不能排除某个模组前提空真。未覆盖其余开关组合、逐槽来源和逐事件制作条件。

### F4 整步和授权

[数学定义 26–28、115–138](../../../docs/math/foundation/state.md#L115) 要求以整步为界。 [Machine 42–54](../../Calculus/Machine.lean#L42) 的 observe 取日志前缀后逐席展平。[exact_event 116–126](../../Space/SafetyExact.lean#L116) 对任意成功边保证恰追加一个事件，后盘、光标、消息及同标签后继唯一。[PrefixLaws 18–53](../../Rules/PrefixLaws.lean#L18) 给出自身日志重放与空日志起点的截回。上述结论单独不能保证消息发给了正确的人。

[Driver 125–134](../../Rules/Driver.lean#L125) 将 observe 和 observeGrouped 分开。[Protocol 113–132](../../Rules/Protocol.lean#L113) 后者按同一 len 对主人公单席或明示授权三席计每步“选择”条数，再删全零向量。授权是调用方传入的布尔值，不证明调用者身份。[ReviewPrefix 60、122–155](ReviewPrefix.lean#L122) 另证固定状态下非 J 初见与传入秘密参数无关、分组拼接、抽取一个坐标后删零及整组截回。固定状态结论不比较两个不同隐藏盘面。分组引理在独立验收文件中，不能计成 34 项中的独立声明。

**反例检查**　0、1 各收到一条选择，分两步得到 [(1,0,0),(0,1,0)]，同一步得到 [(1,1,0)]。单席各自删零后均为 [(1)]，反推联合次序会丢信息。仅 J 收到的步不给主人公留组。同席两条同值回执仍计 2。

**转写检查**　[DealMove 47–53](../../Rules/DealMove.lean#L47) 排除从者后计算已结清位置。④[方向与提交 71–76](../../Rules/Placement.lean#L71) 分两步，⑤[强制 68](../../Rules/Forced.lean#L68)、⑦[事件 55](../../Rules/EventChoice.lean#L55) 用多选条件。[History 40–42、81–92、118–134](../../Rules/History.lean#L40) 在冻结与当前两侧优先读已结清位置，按键取净差，再对全体可见的不同结果消息作跨消息“同时”标记。盘面多格可同在一条盘面消息中。该标记不参与选择计数。未逐分支证明所有可达发布无漏报、重报或泄露。

### F8 可达、进展、停止和终止

1. **原始域**　[F8 76–105](../../../docs/math/foundation/state.md#L76) 从零步闭包出发。[GameReach 10–18](../../Rules/Reachability.lean#L10) 只需真实初始化和 [Reach 240 起](../../Calculus/Machine.lean#L240) 的原始成功步。由 [reachable_H、reachable_inv 33–44](../../Rules/ReachableInvariant.lean#L33) 导出保持，无需先假设以后都可推进。[Inv 40–115](../../Rules/Invariant.lean#L40) 包括版图密上界、全场护、置牌见证、字母排列等。注意 PriorOnly 明写 eventStart 与 used，不能仅凭名称推出任意新增引用都向前。Clock 对第 1 轮日 0 还列出决战准备、答题和终局，不能仅靠该字段证明这些组合不可达。未找到对应可达坏前缀。
2. **原始停止域**　[domain 54–63](../../Rules/PrefixLaws.lean#L54) 在可达点给出成功空域等价已有胜者，成员等价存在成功边。[reachable_modes 13–30](../../Rules/Reachability.lean#L13) 对每个非终局推出 Progress、Ready 和 ReviewedProgress，并分别导出两种存在性。[Laws 16–60](../../Calculus/Laws.lean#L16) 的模式互斥、非法无边、终局无边和确定性合用，才得到每个合法标签恰一后继。查询报错不算成功空域。
3. **有效域**　[Policy 26–38](../../Calculus/Policy.lean#L26) 保留同一原始后继。[EffectiveExact 60–68、95–105](../../Rules/EffectiveExact.lean#L95) 的 reviewed_iff 还需规范化成功且有节点。对可达非终局可从成功原始边和 [edge_iff](../../Calculus/Laws.lean#L30) 取得，终局另用 terminal。200 点保留结束、御神木及未被拒绝后缀排除的候选，219 点保留放弃，WM 加槽要求当前值小于 30，其余点不筛。[历史见证 140 起](../../Rules/FriendlyReviewHistory.lean#L140) 有可读性与候选前提，full_scan 在实际六友好点接入。未独立逐字段证明条件键与中文完全一致。 [Driver 36–40、105–108、125](../../Rules/Driver.lean#L36) 的 step 仍走原始分派，查询有效域不会强制后续输入有效。
4. **自动段**　[FinaleCost 215–222](../../Rules/FinaleCost.lean#L215) 对任意成功自动边证自然数秩严格降，[reachable_descent 32–34](../../Rules/Reachability.lean#L32) 的可达参数未用，底层结论更强。[CostExpand 14–19、30–70](../../Space/CostExpand.lean#L30) 以剩余输入长度和秩作字典序递归。成功返回时可重放且无待办自动步，可停在选择、抽取或终局。认证、规范化或执行错误另返；仅凭成功后置条件不能推出每次 advance 都成功。
5. **整场**　[LocalEdge 80](../../Rules/ProgressTransit.lean#L80) 存在量化有效标签，[Rest 7](../../Rules/ProgressFinite.lean#L7) 反向排列后继和前驱。[accessible_within 45–52](../../Rules/ProgressRevisitAccounts.lean#L45) 的全路径位置包含前提由 [Termination 9–29](../../Rules/Termination.lean#L9) 内部以 reachable_within 提供。任意原始可达点都有 Acc，且无有效后继当且仅当胜者列非空。[maximal_ends 33–85](../../Rules/Termination.lean#L33) 用有效边蕴含原始边保持可达，先排除永不终局，再取首次终局。every_game_ends 是解析成功制作的特例。没有预设统一步数，也不要求过去已按有效域走。

**证明内部的停止域**　[ProgressLeg 7–18](../../Rules/ProgressLeg.lean#L7) 的七个界点为轮初任意、五任意、六友好、九任意、换日、分流、答题。Leg 允许零步，只限制每条边的来源避开界点，末点不限。[ProgressFinite 22–30、65–109](../../Rules/ProgressFinite.lean#L65) 对普通段用局部高度和重复秩，对妹妹内调用 SingleCall 排除段内重入。界点到界点要求先走一条有效边，再接 Leg，因此相邻界点也受管，零步不会要求自身严格下降。未再遇界点的路径由段内归纳处理。[预算 15–28](../../Rules/ProgressRevisitAccounts.lean#L15) 依地址选余量，[Within 32](../../Rules/ProgressNewAct.lean#L32) 限定有位置者属于实体。界点可以继续行动，不能当成无有效边的终局。

**反例边界**　按[既有 WM 推导 5–9](infinite.md#L5)，女学生同一声明反复遭拒，原始历史和 EX 增长，未必到日末。有效域在 29→30 的拒绝后对条件不变的同键排除重试。原始无限路径含外部选择，既不反驳自动下降，也不反驳有效终止。本次未重放。

## 交付边界

本次检查声明、部分证明体、规则表达、调用方向、样例字段和报告链接。未重做来源逐条裁定、全部辅助引理、九模组合法历史、编译产物、严格验收、UI、分席鉴权、求解或决策验收。没有修改引擎、事实、规格及发布清单。独立静态结论不能替代同版本构建验收。

