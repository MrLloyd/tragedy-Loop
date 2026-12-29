# 正式单步复用分项验收

依据[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[有效键及逐位置复审](../../../../docs/inverse/joint-reuse-representation-check.md)与[原链测量](README.md)。原域为九配置四席的合法原串与同一授权投影下全部有限成功整步史，包括静默尾。按 ADR-002、006、007、017、019，[实现](../../../Protagonist/StepReuse.lean)仅依赖 History 及标准库。单步值由正式 Round.program 决定，不增规则、目标筛选、调度、决策或界面依赖。原链 F 重复执行 2744 次只是基线。

## 接入契约

- Owner 固定会话、规则、表示、求值版本、受众与有序席列。Plan 带实例号、查询版本、完整 Query、许可与 seatsFor 及席序等式。表按 Owner 索引，试算和票按 Plan 索引。索引是 Lean 类型约束，不能鉴别外部身份。接线必须从可信会话和已受理请求构造，重开分配新会话，变更所有者从空表开始。
- 按[协议](../../../Protagonist/Protocol.lean)先核 versioned、intake、明示授权、extendsOld 与 recorded。more 沿用计划，正常追加可携同所有者纯表进入新计划。resume 表示前次成功提交后开始下一请求，不检查协议或批准提交。失败和临查只取 discard，丢弃增量和票，记录分支不推进。状态不可变，重试可以重新未中。
- [调度](../../../Protagonist/Schedule.lean)中提示和结构取实际压缩再解析的串，通用页取原串，追加取 Hit.writing 与完整旧态。每处只调用一次 request，使用第一分量的 answer.value 并把第二分量传给下一次调用。normValue 和 execValue 是证明投影，勿另调一次。Address 取来源、turn 或旧项绝对号、逐层调用点、列表下标、出现序及返回槽。newest 逆序存全部带键票，按反序恢复。不同模式、深度和目标由上层决定访问顺序，不缓存 visit 或聚合结果。
- 先查私有增量再查底表。散列仅分桶，DecidableEq 比较操作、完整原串、State（含日志与控制），执行再比完整 Normal 和 Label。值保留 Except 及内部 Option。命中直接返回旧 Cell。检查本次 Lake 生成的 StepReuse.c，request 中仅 lookup 返回标签 0 时调用 original。长日志、标签格式化、桶内比较、持票与合并仍有成本。

## 证明及实测

[验收程序](StepCheck.lean)用 Lean 4.19.0 构建依赖并解释执行，复算命令见下。14 项签名及传递公理通过。write、after、committed、resumed、once 使用 propext、Classical.choice、Quot.sound，其余仅 propext、Quot.sound。未新增公理。

|定理|范围|
|---|---|
|exact_result、hit、write、after|带证原值、命中不写、未中写入、其他键保持|
|trace、committed、resumed|每次多一张原地址票且旧底表不变，合并逐键等于试算，跨计划重新开始仍相同|
|once|任意有限串行 Chain 含交错键和成功提交，按实际 miss 标记计数，初有为零，否则至多一。撤销后重试另算|
|norm_eq、exec_eq|任意状态及实参的正式结果全等，无可达性假设|
|edge_eq、search_eq|[提示](../../../Protagonist/Search.lean)保留 explored、失败、首中与 nextRows。正规化只在未命中、未剪枝、正余深时请求|
|follow_eq、children_eq|[森林](../../../Protagonist/History.lean)保留成功步数、失败和两种标签域。仅在 inspect 通过且正余深时进入 children，逐位置保留重复与静默后继|

[FS 路径](../fixtures/same.json)重放前五步。首步与第 5 步（席 0 静默）对两操作各查四来源的 16 个有序配对，检查首次未中、再次命中和两张票。核对正式后继、快速与原域、同游戏键空格异串、同正规形异模式或值、讨论席差异、异史和追加后撤销。构造同桶同盘异日志、异控制、重复地址、终局空值、调用未返回、输入形状错误。构造数据仅测单步边界。未授权联合及所有者差异另作类型层检查。

本项没有证明调用者正确赋址、身份来源、旧态可达、整请求原子提交、全搜索覆盖或实际入口已逐次经过表。未改发布物、未跑原 36 条或压力测试。待初始化接线、主调度合成、独立反例复核和等工作量测量后另验。

在 lean 目录依次执行，任一命令失败即停止。

    lake -f protagonist.toml build Protagonist.StepReuse Protagonist.GameKey
    lake -f protagonist.toml env lean audit/joint/reuse/StepCheck.lean
