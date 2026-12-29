# 第六步执行链的独立复核

复核对象是 ADR-017 的[实际入口](../../Protagonist/Main.lean)、[第六步的表示证明](../../../docs/inverse/joint-history-search.md)与[原始定义](../../../docs/inverse/solution-space.md)。反例先按原始成功步和实际交付推导，再追至调用方。[有界差分](history-cases.md)单独给出范围和数值。本页不对无界问题用样例归纳，也不把协议层的人工核对计入 Lean 传递公理结果。

## 从输出逆查

|倒查位置|核实的调用与前提|撤销前提的风险|
|---|---|---|
|[Projection](../../Protagonist/Projection.lean)、[Schedule](../../Protagonist/Schedule.lean)|`report_iff` 对正常会话的实际 `run` 结果给出键差集、批内无重复、每项都有原见证。增量仅从本批新增的保存项按生成顺序抽取。实际结果调用 `Hit.wire` 后才附上边界信息|若按键先删保存项，第 90 步耗次不同的两条路径只剩一条，后续可能漏键|
|[游戏键](../../Protagonist/GameKey.lean)、[去私文](../../Protagonist/Canonical.lean)|先由合法制作算键，仅在答复归空标题和日历秘密说明。按[判同](../../../docs/inverse/script-key.md)核对可选字段、来源歧义与公开文字。调用处不回送原串、私信、控制栈或日志|仅重放同键的任一制作不足以还原原路径。MZ 以“终局”为公开事件名，说明含“作答”和零字符，检查压缩、解析和正式重放后仍相同|
|[Fairness](../../Protagonist/Fairness.lean)|`Covered` 仅用于无反证的会话。旧项只须是新初见下的合法锚点。在参考目标改变后，`append_covered` 用 `transfer` 取得此项。已验和未决的并由 `pending_iff` 钉住。只有实际通用格推进已处理的通用地址数|旧命中失效不能用来排除更早的未决路径。前缀中点和同目标新版本均须重建。只记录的消息由 `record_covered` 保持正常目标不变|
|[Equivalence](../../Protagonist/Equivalence.lean)、[Writing](../../Protagonist/Writing.lean)|`universal_iff` 经两次对角线和原串满射，先解析实际输入，再按 `begin?` 进入原根。`per_history` 用空初始日志和逐步追加恢复原始标签列。按原串和原标签量化，深度可取所给路径长度|若只查结构族或把原串压缩再解析，无法保证原写法。末位零字符须用独立长度|
|[HistoryProof](../../Protagonist/HistoryProof.lean)、[History](../../Protagonist/History.lean)|每个子树同时保留本点和精确末端，`fits_of_replay` 只在已交付消息或组前缀矛盾时排除整支。用当前正式可达性定理核对非终局的合法出边和求值成功，终局没有后继|第 4 步已匹配但第 5 至 8 步静默。到字面相等即返回会漏掉四个停点。单次原子发布不能把不同席切在不同位置|
|[Stages](../../Protagonist/Stages.lean)、[Propagation](../../Protagonist/Propagation.lean)|`forest false` 直接遍历正常域。`forest true` 的逐步完整性另需 `PlacementLaw`。首命中仅为补充，可靠性用 `search_sound`。排序不删标签，FS 槽收缩仅用于提示。严格删除才唤醒相关关系，每次至多增添关系总数个任务，初始域大小给出删除次数上界|撤销配对或来源假设时仍有通用域。局部支持稳定不等于存在共同赋值，患者案同一历史无法同时增不安又收到未发生|

核对 [DealPlace](../../Rules/DealPlace.lean)、[Placement](../../Rules/Placement.lean) 和 [History](../../Rules/History.lean) 的配对前提。后手及三个主人公各为独立放置边，落点按实例单射，每次新增的背面有公开盘差，本人的暗置实参紧随盘差。每次主人公仅放一张。剩余放置边数依节点为 4、3、2、1，下一盘差序列相应下标处才是翻开。没有到达翻开时不检查牌面。首牌和早停均不要求无关私信。全域逐历史等价只用完整标签域的 `forest_complete`。

旧队列不回填。累计额度达旧队列长度加 `3 × (i+1)` 时覆盖第 i 个通用地址。`advance_add` 和 `eventual_hit` 合用说明持续正额度分片最终覆盖并保留给定有限历史。实际一格可能很大，数学覆盖不提供固定时间或内存上界。正常启动还须成功构造计划，`prepare` 仅读取模组号和常量表，[九配置差分](HistoryCases.lean)实际核过全部九种返回成功。有限空批为 `partial`，错误由 `commit` 保留旧会话。

## 权限、近邻反例和边界

- [Protocol](../../Protagonist/Protocol.lean) 从 `serve → request → handle` 读取每行。生产入口先要求联合列全有席号，[Input](../../Protagonist/Input.lean) 再验授权、每列必须在原顺序、初见秘密为空、消息种类和组矩阵。内部 `intake` 允许省去席号，正式联合请求不可省略。四受众由调用者持有相应记录和进程授权。一个进程的 `more` 只续当前版本，不能替换受众。
- 选择组先投影各席再删全零行，各行宽度固定。逐列数值前缀与逐列消息前缀一并检查，故即使某席以前在某组为 0，也无法通过追加把它改成 1。若总回执超过 1，缺组不能推断。临查返回旧内存，版本为空。自动记录保持正常游标，后续追加同时核对正常和记录两份前缀，不能利用临查撤销已记录的历史。
- 初见的形式化有一项调用前提。原始外层观察要求所有已交初见等于首列，且每个正式初见等于该公共值。`Query.agrees` 仅检查后一项。若直接给一个只改了第二席初见的冲突请求套用内部 `OriginalHistory`，首列和所有消息仍可能有见证。实际 `intake` 比较全部列后才进入 `accepted`，否则进入独立反证分支。已复编 [Run](Run.lean) 新增的 `whole_history_iff` 与 `different_headers`，前者在正常会话合取全列初见相等，后者独立排除异初见的任意原串与路径。
- 两种全域反证分别看公开初见和 LL 字母。正式 [Protocol.first](../../Rules/Protocol.lean) 的三席只在秘密许可处依席位，主人公均不在作者席，其他字段由同一初态公开。三列公开值不同不可能同根。LL 仅第一轮在 [Flow.start](../../Rules/Flow.lean) 点 4 抽取，[六行分配](../../Rules/FinaleLayout.lean) 逐席一次且互异，至点 6 发牌必已交付。以后 [Cycle](../../Rules/Cycle.lean) 进入下一轮时轮号已变，即使重过手下初区也不重抽。联合初见所有列均空时不能套用这个反证。协议冲突分支独立于正常会话的 `Covered` 归纳。
- 发现并复核了两处[边界](../../Protagonist/Boundary.lean)标注。点 5 先发决战准备盘差再发商议尾项，原标注被抹成“所交记录”。失踪发生后再发实移和密谋盘差，原标注一直停在判定。修正后保留商议前的转段，区分判定的槽差和后续效果。只有已识别的记录段可以延后自动询问，标签不传给求解器作剪枝。

## 复核命令

按[差分命令](history-cases.md)配置 Lean 路径并进入 `lean`。独立把 `per_history` 与键定理的右边展开到 `Json.parse`、`Flow.beginGame`、整列初见与 `replay` 或 `Reach`，检查左边的实际 `Session.run` 和完整日志。对 `per_history`、`report_iff`、`pending_iff`、`key_union_iff`、`record_covered`、`start_covered`、`append_covered`、`advance_add`、`eventual_hit`、`forest_fast_complete`、`forest_total` 逐项检查传递公理，只有 `propext`、`Quot.sound`、`Classical.choice` 的子集。重验可用[入口与签名](Theorems.lean)和[会话不变量](Run.lean)。以下九条边界断言全部通过。

```powershell
lake -f protagonist.toml build Protagonist.Projection Protagonist.Main
lake -f protagonist.toml env lean audit/joint/Theorems.lean
lake -f protagonist.toml env lean audit/joint/Run.lean
@'
import Protagonist.Boundary
open Joint
def entry (k : String) : Msg := ("盘面",["阶段","=",k,";"])
def reads (ms : List Msg) := ms.foldl Delivery.read {}
def hit : List Msg := [entry "7",("事件",["失踪","发生"])]
def move : Msg := ("盘面",["角色","大小姐","=","医院","活",";"])
def extra : Msg := ("盘面",["实物","医院","密","=","1",";"])
def meter : Msg := ("盘面",["槽","=","1",";"])
#guard (reads [entry "决战准备", ("商议",["一致放弃"])]).tag == "决战准备"
#guard (reads [entry "C推理"]).tag == "C推理"
#guard (reads [entry "9", entry "1"]).tag == "⑨结束"
#guard (reads (hit ++ [move,extra])).tag == "⑦效果反馈"
#guard (reads (hit ++ [entry "8"])).tag == "⑦效果收束"
#guard (reads (hit ++ [meter])).tag == "⑦判定发生"
#guard (reads [entry "7",entry "8"]).logOnly
#guard (reads [entry "7",("事件",["失踪","未发生"]),entry "8"]).logOnly
#guard !(reads [entry "7",("事件",["失踪","未发生"])]).logOnly
'@ | lake -f protagonist.toml env lean --stdin
```
