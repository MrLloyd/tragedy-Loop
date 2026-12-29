# 四席规则包的可达性、有效路径与回放

本记录针对 [Round.program](../../Rules/Round.lean) 和实际入口。可达的量词独立重写于 [Invariant.lean](Invariant.lean)、[Progress.lean](Progress.lean)、[Termination.lean](Termination.lean)、[Effective.lean](Effective.lean)、[History.lean](History.lean) 和 [Replay.lean](Replay.lean)。验收范围以 [F8](../../../docs/math/foundation/state.md) 为准。项目裁定只在有效边上应用。原始合法边保留被拒后重新声明的可能。

## 分项机器命题

|问题|声明与量词|核查方式|
|---|---|---|
|可达保持|[reachable_H、reachable_inv](../../Rules/ReachableInvariant.lean)，任意 c,s，开局成功且经任意有限条原始 step 到达 s 即推出 H 及其 Inv 投影|初态由 Casting.parse 与 Installed.initial 建立，Reach 只有 initial 和 extend。无玩家策略、筛边、当前 H 或后继成功假设|
|可推进|[reachable_progress、reachable_modes](../../Rules/Reachability.lean)，同一可达集的每个未定胜负状态有下一步|域与实际执行的双向见证见 all_modes。终局无边及同标签结果唯一见 [Laws](../../Calculus/Laws.lean)|
|自动下降|[reachable_descent](../../Rules/Reachability.lean)，每条可达原始自动边严格降自然数秩|[FinaleCost](../../Rules/FinaleCost.lean) 的全图检查包括内联触发、余段与到期，原始非自动边不受此下降假设限制|
|有效域双向一致|[reviewed_iff](../../Rules/EffectiveExact.lean) 把正式 reviewStep 展开到原始成功步及 F8 的完整后缀判据。第六阶段仅检查可拒绝的声明和 WM 纯加槽，其余标签不变|full_scan、Log.witness_history 证明历史扫描含义，空标记也须由实际历史推出。有效域的非空和所有保留结果直接由 reachable_modes 与 reviewed_iff 给出|
|有效整场终止|[every_game_ends、maximal_ends、effective_no_infinite、effective_stuck_iff](../../Rules/Termination.lean)，对每份合法制作及任一原始前缀，从这里继续的所有最大有效路径有限且到达有胜者的终局|验收直接以 reviewStep 量化每个后继，不传入策略、有限步数、终局存在性或既定阶段的证明。另证无后继恰为有胜者，排除因空域或求值错误停住|

## 保持的归纳依据

- 由 [初态与分量合取](../../Rules/Preservation.lean) 和 [正式归纳](../../Rules/ReachableInvariant.lean) 合并。独立验收逐个取出结构、未启用量、段界、位置、实物、行动牌、时钟、字母、程序地址、前向引用、已提交集合的无重性，以及轨迹、放置余量、待办和末端输入约束。首队长、商议、复原和发牌均取同一历史的前缀。不存在给中间盘补初值的分支。
- [位置](../../Rules/Position.lean) 覆盖名册与身份、转校生和临时工、在场与死亡关系、跟随和移除。[未启用量](../../Rules/Inactive.lean) 按写入而非最终输出检查。实体筹码只用名册内位置，版图只允许密且不超过三，护卫总量不超过一。
- [结算分类](../../Rules/RequestGraph.lean) 对安装的所有节点逐项核查。普通增加由 [轮初、日初和行动牌](../../Rules/FlowRequests.lean)、[事件](../../Rules/EventRequests.lean) 与 [死亡触发](../../Rules/DeathRequests.lean) 建立。只减分支 [反查空列](../../Rules/PlainRequests.lean)，经五任意、六友好、升槽退回时使用实际出口守卫。自动死时读预写，选择死时读已提交请求。护卫可能涉及的分支只由 [强制与任意](../../Rules/PowerRequests.lean) 和 [友好](../../Rules/FriendlyRequests.lean) 推出。最终用 [实际冻结收支](../../Rules/EventStockGraph.lean) 归纳。没有将违约请求截断、把不合规目标过滤掉或把来源合规加入可达条件。
- [整场下降](../../Rules/ProgressRevisitAccounts.lean) 以轮日推进、阶段顺序和重返段为单位。附身取余数，决战取余题，任意能力按可用完成键，友好按完成、WM 可升余量与同条件拒绝。位置约束由真实历史导出。重返之间的控制边按已检查的图下降。没有在项目筛选以外再缩减分支，也不将实槽 30 和 31 合并。原始路径可无限的反例见 [infinite.md](infinite.md)。

## 入口与验收层次

[DriverProof](../../Rules/DriverProof.lean) 证明定位后的每页与完整域切片相符，组页保持次序，页面上每个后继即原始 step。[DriverReplay](../../Rules/DriverReplay.lean) 对任意起始会话证明显式重放与逐步执行一致。expand 返回的标签后缀原样 replay 得到同一会话，删去其中补入的自动标签恰好得到最初输入。证明使用实际 JSON 循环。[PrefixLaws](../../Rules/PrefixLaws.lean) 对任意实际历史从自身日志重放，并证明每一个截点的历史、逐席投影与当时相同。[ReviewPrefix](ReviewPrefix.lean) 在相同制作与标签序列的两条可达路径上证明完整状态、未来重放、有效域及读取结果一致。各独立验收的公理输出只允许 propext、Classical.choice、Quot.sound。

复跑时在 lean 目录先执行 `lake build`，再运行 `python -B -X utf8 audit/algebra/verify.py --strict`。

|实测|结果及边界|
|---|---|
|[隔离运行](paths-6c4ffd06fd.json) `python -B audit/algebra/paths.py --record`|九配置 21 局含新增转校生，2065 步。对照标签、轮日阶段、逐步消息、四席和胜负。旧程序只供对照。按 F4 独立加入 22 条同时标记，撤下 WM 同因重复失败 4 条|
|[独立复算](independent-6c4ffd06fd.json) `python -B -X utf8 legacy/verify.py independent`（仓库根目录）|17 条路径与两条对照结局。隔离进程退出后复算控制、商议、域、F3 盘面、消息、观察和胜者。盘面与事件消息分别篡改并检查首差。未覆盖的内部列不能据此认定相同|
|[改选](branches-5964de9965.json) `python -B audit/algebra/branches.py --record`|2842 次改选，7584 个追加步骤，数量差均为 0。它们是抽查，不作穷举结论|
|[同机分页与回放](timing-6c4ffd06fd.json) `python -B audit/algebra/performance.py --record`|FS 域 40320，首项中位 7.473 ms、首项进程峰值工作集 35033088 字节。全量与分页并集一致。LL 整组域 827240261886336764177，首、末、越界、中间及大于 64 位的偏移均核对，峰值工作集 41979904 字节。机器同时在做构建，时间供复验参考|

首项相较旧候选同机测得的 0.633 ms 较慢。全量 760.781 ms，分页遍历 1218.117 ms。数据只代表本机当次运行。以上核验与[来源、发布和回退](release.md)合读。
