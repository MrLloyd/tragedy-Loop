# 递归单步复用隔离验收

依据[核签](../../../../docs/inverse/joint-reuse-signoff.md)及[位置复审](../../../../docs/inverse/joint-reuse-representation-check.md)。按架构 02、05 和 ADR-002、006、007、017、019，九配置的单席或明示联合授权目标仍取同一路径的完整消息和选择组。保留原串及每个有限成功整步史，含零步和静默。只替换正式正规化与执行调用。无新增规则、权限、外部数据或上层依赖。

## 调用约定

[StepTraversal](../../../Protagonist/StepTraversal.lean) 只导入 [StepReuse](../../../Protagonist/StepReuse.lean)。在 Joint.StepReuse.Traversal 下，hint w s d t turn 用默认开关，full w s d t page 取 .structured turn、.raw turn 或 .prior absolute。绑定一次返回，取 .val.value 和 .val.trial，后表直接交下一调用。不得为取第二分量重做调用。目标固定为 t 所属计划的 query.target。调用方仍须保证 [初始化](init-check.md) 的 P/F 实际压缩再解析串、U 原串、A 旧命中的原串与完整前缀、各自局部余深和初始 prior 绝对序号。类型不能证明身份来源或这些实参真实。

- [提示](../../../Protagonist/Search.lean)先判全等，再按原开关查前缀，正深才正规化。first 依 nextRows 原下标正序，成功执行进入下一深度并按 explored 计数。首中不访问右尾，先前失败仍合并。
- [森林](../../../Protagonist/History.lean)失配只记 cut。零深用原 inspect。正深先求后继再前置本点。F/A 取快速域，U 逐位置取 n.labels。allRows 先处理右尾，再让左支读取其后表，join 仍左接右。正规化空值、两种错误和成功计步分别保留。
- newest 逆序保存实际请求。计划、来源和绝对位置定根。每层 edge 或 follow 帧的 index 和 slot 为实际列表的零基下标，occurrence 是访问次序，右折时等于右尾长度。固定调用点正规化和执行为局部第零槽，成功后递归为下一槽。沿帧去父前缀可定位子调用，同标签异槽不合并。成功执行票的后态和余深可定位无下一张票的停点。根直接停止时由入参和报告还原，无虚构请求。票不缓存聚合报告。

## 证明与复验

Run 的子类型谓词同时约束完整结果等式和 Calls。done 不动表，ask 单次取票，bind 串接实际后表，map 只变返回。列表按尾、搜索按深度递减。Calls 仅允许空链、真实 request 和顺序连接。Calls.extend 可接任意后续 Chain，接 stop 后用 once 得到任意初表和键的未中上界，已有键为零。hint_eq、full_eq 比较整份 Report、Forest。hint_chain、full_chain 针对同一次求值的后表。两项等式和 Calls.extend 仅依赖 propext、Quot.sound，两项链定理和 bounded 另用 Classical.choice。

检查 Lean 4.19.0 生成的 StepTraversal.c，ask 调用一次 request，无直接 original 调用。原 search 和 forest 出现在规格闭包中，first 和 allRows 的执行体仅对带票 visit 回调应用三个参数，不求规格闭包。规格值延迟传递，避免严格求值额外运行原搜索。此核对限当前构建。

[TraversalCheck](TraversalCheck.lean) 以 [FS 样本](../fixtures/same.json) 正式初始化并走四步，按席 0 形成目标，逐字段比较深度 0、2、4 四路与原定义。检查跨来源复用、旧项位置、失配不请求、同制作前置空格分键、首中空尾及静默延伸。构造终局、错误控制栈、同标签两槽夹非法输入、先错后中和先中后错，另用不同状态检查拼接方向。构造例不主张正式可达。复算命令见下。

该分项未接调度。整请求提交撤销、会话权限构造、旧态可达、正式枚举和投影忠实、全域公平性及独立入口复核仍依赖上层或既有前提。未测性能，未启用。

在 lean 目录依次执行，任一命令失败即停止。

    lake -f protagonist.toml build Protagonist.StepTraversal
    lake -f protagonist.toml env lean audit/joint/reuse/TraversalCheck.lean
