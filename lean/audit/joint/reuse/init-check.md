# 原串初始化隔离验收

限[核签](../../../../docs/inverse/joint-reuse-signoff.md)允许的 3.3、3.4 初始化子项。沿用[原定义](../../../../docs/inverse/solution-space.md)的四席九配置、主人公单席或明示联合三席、初见至首次决战入口或直接终局的适用观察。每个原串和有限合法标签史逐一取证，逐列消息与授权组在同一路径匹配。只在答复投影游戏键。未增加运行数据来源。

## 调用与还原

[Main](../../../Protagonist/Main.lean) 经 [Protocol](../../../Protagonist/Protocol.lean) 的 serve、request、handle 进入 [Schedule](../../../Protagonist/Schedule.lean) 的 run、advance、one、workItem。旧项先按 prior 队列顺序 continueAt，不初始化，出队一次，turn 不动。否则每次访问对应独立 turn。除三的商给提示下标或经 diagonal 得结构层与下标，余数决定 P、F、U。空族项无票，仍扣一页。P、F 取实际 JSON 的 compress，U 直接取 writing。Ticket 只在本次使用，携带 turn、分支模式、所需深度及原串，绝对位置不写入共用树。重复位置逐次消费。A 的位置由初始 prior 长减当前剩余长还原。

[初始化](../../../Protagonist/Initialization.lean)的表归计划及版本所有，条目依赖实际 q，查表比较完整 String。程序及 extra 为固定常量，同串唯一确定解析值及正式初态。相对树以构造子区分短路点，按下表还原。去掉票根即回到相对位置，同一相对槽在不同 turn 下各有一次逻辑访问。

|终点|顺序及返回|
|---|---|
|syntaxError|Json.parse 原错，未进 begin?|
|invalid|解析得 j，begin? 内 Casting.parse 原错，外返成功 none|
|failed|解析得 j、制作得整行、Flow.beginGame 原错，begin? 传错|
|tested|前三槽成功，再存 agrees 的布尔值，begin? 返回对应初态或 none|

这五个操作在本范围没有其他独立需求。每个原串的实际子槽在未中时各求一次，随整棵树一起保存。命中直接读树。正式正向内部再做的制作校验不变，不记为节省。检查 Lake 生成的 Initialization.c，fetch 先 lookup，仅空分支调用一次 compute。Schedule.c 的 one 调用一次 workItem，没有再求 batch。表头为请求私有新增项，表尾共享旧值。命中不增长，未中前置，查找成本随条目数线性增长，未设驱逐或内存上限。

## 证明及实参

- compute_eq、fetch_eq 给出原解析与 [begin?](../../../Protagonist/Search.lean) 的完整嵌套返回等式。Entry.correct 约束整树。retained 和[专项](InitCheck.lean)的 hit_unchanged、one_keeps、advance_keeps 验证新项可查、命中不增及成功续算不丢已有项。
- visit_eq、workItem_eq 按来源回到原 suggest、examine、universal、continueAt。首中仍用 search，结构用快速森林和实际 cap 预算，通用用原森林和内层对角深度。错误、空页、次序和重数一并比较。Plan.Shared 未改，原 layer_eq 和 page_eq 保留。
- one_eq 给出实际提交，one_strip、advance_strip、run_strip 只清初始化表，按原 batch 与 accept 的非执行归纳规格比较任意额度，包括错误、blocked、完整 JSON 和其余全部会话字段。反向旧会话补空表即可。forget 单独清制作族字段。相应等式均无命中、合法性或非空前提。
- [公平性](../../../Protagonist/Fairness.lean)的 accept_covered 和 advance_ok 使用真实提交的表及原 [batch_ok](../../../Protagonist/Equivalence.lean)。正常会话从空 prior 或已证可转移的旧 saved 建立 Covered。每次成功推进一个旧项或新地址，追加仍从新域覆盖。冲突不套用正常进展。新建、重开、追加、blocked 均用空表。auto 仅记录时保留旧表，more 按旧计划，commit 失败恢复旧记忆，临查返回旧记忆。以上协议分支按源码核对，未新证整个传输层。
- 原始可达性、制作合法性、投影忠实及正式规则适用性沿用[既有前提](../../../../docs/inverse/joint-reuse-depth-check.md)。未重新翻译规则，未验证外部资源上限。UI、适配、决策器、正式正向与发布清单不变。

## 复验

在 lean 目录用 Lean 4.19.0。

```powershell
lake -f protagonist.toml build protagonist Protagonist.Equivalence Protagonist.Fairness Protagonist.Projection continuationCases
.\.lake\build\bin\continuationCases.exe
lake -f protagonist.toml env lean --run audit/joint/reuse/FamilyCheck.lean
lake -f protagonist.toml env lean --run audit/joint/reuse/InitCheck.lean
```

构建与 continuationCases 通过。两个 Check 实测用 lean -c 和 leanc 链接 continuationCases 响应文件中除测试主对象外的依赖，避免解释执行耗时。原 [FamilyCheck](FamilyCheck.lean) 类型、正层预算及替换测试通过。专项用 spent、same 按原序补席号。P、F 连续两页仅一项，结构非空且保留重复历史。分批与合批比较保存路径及答复。另测替换族重复项、turn 2 和 8 的空串、合成通用票的同串和前置空格、制作拒绝、初见失配、首中和森林两种失败次序、拒绝未授权、临查、追加、重开、记录后续算及冲突。失败顺序使用构造报告，未伪造正式可达错误。失败回滚另查 failed_keeps。

逐项 #print axioms 检查两个 Check 所列命题及 batch_ok、advance_ok、advance_add、run_covered、history_union_iff、key_union_iff、per_history、report_iff，只见 propext、Classical.choice、Quot.sound 的子集。

[基线](README.md)的 F 初始化 122 次重复为既有记录，本轮没有复测 36 条或测量提速。跨版本纯表、执行边、匹配与搜索子树共享、全规则传播及独立实现复审仍未完成。不作全链去重或发布结论。
