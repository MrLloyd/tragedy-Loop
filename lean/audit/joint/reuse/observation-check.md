# O 观察关系分项核验

依据[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[固定层](../../../../docs/inverse/joint-reuse-fixed.md)、[逐表契约](../../../../docs/inverse/joint-reuse-relation-proof.md)、[复核](../../../../docs/inverse/joint-reuse-relation-check.md)与 [ADR-019](../../../../docs/architecture/decisions/019-choice-order.md)。本项对应 3.2、3.4 的具体观察部分。

## 实参和证明

[ObservationRelation](../../../Protagonist/ObservationRelation.lean) 每次只取固定层的一个原地址和一条已具体化路径。原串、解析结果、初态、标签序列、末态和授权目标由同一次调用固定，不能从表反推制作或按相同表合并历史。Address 是层内分配的引用，调用方须独立保存原串和出现位置。Key.restore、Key.unique 证明层号、路径出现号、绝对日志切点和可选授权列号往返、无碰撞。内部下标用自定界一元串，门位另以 O 开头，游标值用十进制。缺列号表示公共组游标，列 0 仍有自己的消息游标。

- 初见调用 [Query.agrees](../../../Protagonist/Input.lean)，根来自 Flow.beginGame。cuts 包括 0 和末点，全部席位在同一日志前缀取值。atCut 只供观察读 log，不是可执行的中间状态。续接时重复检查旧日志，不把全长当作局部余深。
- delta 从正式成功边的 exact_event 得到同一事件。消息按授权过滤再 canon，[choiceGroups](../../../Rules/Protocol.lean) 删除整组全零向量，保留组内零。slices_iff 在旧前缀成立时证明新前缀等价于消息及组增量分别接到旧游标之后。aligned_stop 再要求长度全等。静默仍增加日志位置。
- 每张表读取同一具体路径的整行，含激活位和所有切点游标。已具体化的布尔检查决定是否容纳该行。其余两行仅覆盖本路径私有的未知和停用标记。reserve_safe 证明保留两行，upper_iff 证明缺证不删具体行。未知结果不用于发键。该形式不处理共享外部自由变量的多路径积。
- table_scoped 证明每行地址列与 vars 一致。history_models 对同一完整行逐表给出充要条件。history_pause 对任意出队预算应用 pump_safe。stable_iff 正向由排空后的激活位反查每张表，反向用共同见证和 propagate_iff。at_point、edge_iff、history_iff 分别对照原前缀或停点、成功边、初见及停点。original_iff 展开 [OriginalHistory](../../../Protagonist/Projection.lean) 和 [Start](../../../Protagonist/Equivalence.lean) 的右侧定义，逐原串逐标签史保留正式解析、初始化和成功重放。为避免引入长证书，没有导入这两个上层模块做定义漂移检查。

## 调用边界

[Search](../../../Protagonist/Search.lean) 的 begin? 先验制作、初始化和初见，search 先验全等，再按 checkNow 检查前缀。[History](../../../Protagonist/History.lean) 的 Forest.inspect 先验前缀，精确命中也会继续下探。九配置共用 [Observation](../../../Protagonist/Observation.lean)。[Propagation](../../../Protagonist/Propagation.lean) 经 Input 依赖 Observation，反向导入成环。两处调用只有目标和当前状态，缺少固定层路径引用及初见根。仅对已知投影重复建表没有提前排除收益。

因此未改热路径。接入至少需要在无环的上层绑定版本、授权、原地址与整史，证明未具体化域及跨表自由坐标补齐、恢复和调用结果保持，再独立复审。不得把此处针对单条具体史的结论用于删除整个余类、跳过正式边或提前宣布无解。未改变正向、协议、决策、UI、工作单位或发布物。

## 复验

[ObservationCheck](ObservationCheck.lean) 的 31 条断言覆盖组序、同时、单席删零、跨席无共同切点、零步、空列、静默尾、规范化、9→11、部分尾和未知旁路。构造日志只测试投影。另用[正式样例](../choice-events.jsonl)第 1、85 行起的 MZ、LL 制作和原标签，分别重放至 4、5 步，零步及首次手牌均经 groupedView、intake 验三种单席与明示联合，错误初见拒绝。未逐一重放其余七配置。15 项传递公理检查只见 propext、Quot.sound、Classical.choice。原 [QueueCheck](QueueCheck.lean)、[RowCheck](RowCheck.lean)、[BuildCheck](BuildCheck.lean) 共 86 条通过。复算命令见下。

在 lean 目录依次执行，任一命令失败即停止。

    lake -f protagonist.toml build Protagonist.ObservationRelation:olean
    lake -f protagonist.toml env lean audit/joint/reuse/QueueCheck.lean
    lake -f protagonist.toml env lean audit/joint/reuse/RowCheck.lean
    lake -f protagonist.toml env lean audit/joint/reuse/BuildCheck.lean
    lake -f protagonist.toml env lean audit/joint/reuse/ObservationCheck.lean
