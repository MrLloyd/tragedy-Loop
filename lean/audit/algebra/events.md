# G8 全表、发生、嵌套和返回

2026-12-26。对应[公共流程 G8](../../../docs/math/forward/flow.md)、[各模组 E](../../../docs/math/forward/modules.md)、[G2–4 与 G10](../../../docs/math/forward/algebra.md)。来源、预期、程序分别保留。

|对象|实际表达|核验|
|---|---|---|
|93 项绑定、48 个同名段列|[EventEffects.recipes](../../Rules/EventEffects.lean) 每行包含原键、名称、首段及余段，正式 G8.段列和 G8.分量由该行数据构造。五个可插入目标直接取自两行选择表|[Events.audit](../../tests/Events.lean) 独立读取 Constants.incidents，按键与名逐一等重核对。正式路径没有按编号执行的内核分派|
|发生与调用|[EventOccurrence](../../Rules/EventOccurrence.lean) 先冻结当事人和虚实位，真实发生增加轮及局日序，发送公开名和 J 的依据。AI 由公开名查表，既不记发生也不走事件完成|Events.sweep 以 93 局发生及 93 局调用的冻结输入检查第一候选、实际提交数、计数、首发、公告与出口。含群众、无分支、双段和子调用。每项按图走完，非合法制作覆盖率声明|
|参数与提交|[EventChoice](../../Rules/EventChoice.lean) 逐当事人取段表，先构造独立域，再按 Q3 相容筛选。孤守同地以共享单卡目标坐标取定长词，各自的私信与请求仍由该来源的坐标产生。预写一次，G3 统一结算护卫、移动与死亡|[events_q3.py](events_q3.py) 对 729 个六元组按同卡目的地相等过滤，独立得 81 个。每项两份私信、六个移动来源、四个唯一卡位，含禁行判定，下方另记轨迹首差|
|余段、尾判、χ|[Event](../../Rules/Event.lean) 死时处理完再判余段与中断，完成后愚者清实不安。按发生入口之后每次完整历史比较公开变化，最后经七现象到七步尾。未发生直接转事件尾|医院事故与猎奇杀人的关键人物死亡、完成次数、是否清不安见[死亡核验](death.md)。封锁持续日重复不因追加内部到期记录而算公开变化|

## 运行

在 lean 目录执行。

```powershell
lake build algebra Finite.EventInvariant
lake env lean --run tests/Events.lean 全部 调用
python -B audit/algebra/events_prefix.py
python -B audit/algebra/events_q3.py
```

14:35:38 以正式 G8.单轨 版本核对 186 项，末项 LL.E11 发生 6 边、调用 4 边。另核 MC.E8、AHR.E7 选次元歪曲、AHR.E7 选遗失物三条教主路径，均有 6 次提交、重选两遍、一次事件完成。删去第六层，验证器报「七续/5 悬空续点 七段/6」。测试未设置运行燃料，遇到重复地址即报告，路径只在明确出口结束。

14:35:08 [events_prefix.py](events_prefix.py) 以候选 51c318decc0efe85616bd27e4608cbf91662ac25a908a10f9eb49041b8a4300d 复验原 [Prefix.event_prefix](../../tests/Prefix.py) 预期。两个进程分别从制作独立演进，核对所有前缀边标签、消息、阶段、日、四席历史及可选后继当边消息、四席投影，并对同一程序检查重放全状态。结果如下。

|合法制作|前缀长度|保留、排除和现象|
|---|---:|---|
|MZ.E11|39|保留失踪，连续杀人为非法标签|
|AHR.E7|39|保留次元歪曲与遗失物，冲动杀人为非法标签|
|MC.E6|109|两日均封锁医院，四席都恰收到两次发生、两次封锁和第二次的无现象|

14:39:00 同二进制通过 Q3 81 项逐一选择、提交与四席对照。原三日前缀另检出仙人友好首差。旧版第 139 步的随后响应及第 145、146 步的两个完成尾没有对应帧，共少三条自动边。

14:47:37 调整友好随后、完成及 AI 续点后，以 9a13c77356930cfa1883f81f9458b54cdcf3f73688b9830cd30a224fb4167c8f 复验。三日前缀到孤守共 151 步，四席暗置、同背异面、翻开及截回全部通过。81 个后继的六个带来源参数、选择私信、移动提交消息、提交后实位和选择及提交两处四席历史均一致。实际写入还须判禁行，故同时核对所有直接目标与实际位置。协议核验只读取两程序各自生成的历史，按 Event.Impact 第 3 分量和保留的当事人索引还原来源，另核六项请求与扁平 moves 一致及来源号唯一、未丢失。

14:53:53 以新 AI 出口「友好续成」复核全 186 项。15:00:21 运行加入[同批置换证明](events-order.md)的 tests/Events.lean，静态检查、MC 两例、全部三组六段以及逆序参数、提交、触发与任意席截回通过。

15:40:42 以五对来源及目标的显式绑定复算全部 186 项、三组六段及逐席逆序对照。15:51:37 以 33f7273cd405fd44c3700f61cfae0873e4cfc85d4b24146af164605cd95f1a84 重跑两份独立驱动，三条合法制作及三日孤守前缀 81 个后继全部符合原预期。

## 机器证明

1. [Finite.Event](../../Finite/Event.lean) 的 catalogue_checked 对原表计算，直接段最长 3，子调用行本身仅 1 段，所插入目标最长 2 段。每个首段按是否可调用记 3 或 1，整列求和。教主最多两遍，首批每轨上限为 6。decreases 证明每条活动轨的信用严格减少，空轨保留坐标，address_valid 对任意数量的并行轨证明有活动项就有相应地址。第六层后无静默丢弃。
2. [Finite.EventEval](../../Finite/EventEval.lean) 的 plans_exact、pending_exact、advance_exact 对原式任意快照和输入计算表查找、去头、子列插入并给出等式。查表对任意目录参数归纳后代入实际表，避免对每个键重复展开 93 行。evaluated_decrease 将该结果和合法插入所需的长度不等式相连。
3. [Finite.EventTracks](../../Finite/EventTracks.lean) 的 advancing_exact 处理 G8.余段 原式及全部来源，输入为任意个分量，取每个 19 项效果的调用字段，其余项任意。evaluated_tracks 在实际 Event.library 上给出正式求值等式，任意目标和既有轨道推出下个轨道，并推出第六次后无余段。是否插入由两份表的五对来源和目标决定。alternative_inserted 对任意一条表中选择、任意遍数及余列证明插入。catalogue_checked 无公理依赖，address_valid 和 evaluated_tracks 只依赖 propext 与 Quot.sound。
4. [Finite.EventInvariant](../../Finite/EventInvariant.lean) 的 trace_bounds 和 bounds_preserved 给出 F8 中 Invariant.StageBounds 的初轨与保持，对插入的查表键不作存在假设。全域 H 仍须实例化其他投影，路径检查不代替全域证明。
5. [Finite.EventCapacity](../../Finite/EventCapacity.lean) 从任意求值输入直接约束每个真实写入的段列及上界。[EventProgressGraph](../../Rules/EventProgressGraph.lean) 核对装配程序各地址的全部出口，[EventProgressEnd](../../Rules/EventProgressEnd.lean) 通过实际 Reach 归纳逐边传递上界。unreachable_last 排除第六次提交后仍续行，第六次触发、再触发与死亡尾都保持空余列。[EventProgressBounds](../../Rules/EventProgressBounds.lean) 的 reachable_segments 直接从 beginGame 和 Reach 得到所有可达状态的 Invariant.StageBounds，包括入口、预写、复原和中断后。
6. [EventProgressTrack](../../Rules/EventProgressTrack.lean) 的 reachable_moves 对六层全部七提交入口证明同卡同目的地。普通表取自 [AgreeEvent](../../Rules/AgreeEvent.lean) 的真实筛选及回查。孤守的共享路径由 [EventProgressRoutes](../../Rules/EventProgressRoutes.lean) 逐人回查同一函数，再由 [EventProgressIsolate](../../Rules/EventProgressIsolate.lean) 追溯扁平化后每项的来源，不假定两个来源的名单互斥。

运行 `lake build Rules.EventProgressBounds` 可重建上述全部组合证明。
