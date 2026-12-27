# 实装场景核验

序号沿用[正向规格的场景表](../../../docs/forward-scenarios.md)。这里只使用当前 `Round.program` 和当前导出，数学预期取表中输入与结果。旧路径提供输入及差异定位，不能推翻事实库。下面的入口均为实际断言，表里的“局部”允许代入尚未证明从制作可达的冻结盘。负测在内存副本上做，正式程序不接收伪造状态。

## 复跑

[本轮实测](review-9186e1269e.json)保存场景和条目代入等命令的输出。在 `lean` 下先构建当前候选 `algebra` 和 `algebraSources`。表中简写 L、P、B、I、M 分别对应下面前五个入口。L 无参数时同时核验场景和模组条目，可指定 `场景` 或 `1` 至 `9` 之一单跑。其余同名 Lean 测试在 `tests/`。

```powershell
lake env lean --run audit/algebra/ReviewScenarios.lean
python -B -X utf8 audit/algebra/review_scenarios.py
python -B -X utf8 audit/algebra/bindings.py
python -B -X utf8 audit/algebra/independent.py
lake env lean --run audit/algebra/ReviewModules.lean
lake env lean --run audit/algebra/ReviewConversion.lean
python -B -X utf8 audit/algebra/review_modules.py
python -B -X utf8 audit/algebra/review_event_rows.py
python -B -X utf8 audit/algebra/events_q3.py
lake env lean --run tests/Priority.lean
lake env lean --run tests/SpaceCost.lean
lake env lean --run tests/Events.lean
lake env lean --run tests/DeathArea.lean
lake env lean --run tests/DeathFlow.lean
lake env lean --run tests/Friendly.lean
lake env lean --run tests/FinaleRound.lean
lake env lean --run tests/Finale.lean
```

## 数学 37 项

|号|类型与断言入口|核对内容|
|---|---|---|
|1|负测 B.modules_negative|删实际 G10.区域，医院事故引用出现无定义|
|2|局部 L.events、DeathArea.defense|同批替死、耗护、实际死亡与主死|
|3|负测 L.negative|非终局空 Pick 被正式 normalize 拒绝|
|4|负测 L.negative|分别验证两个样本产生不同后继或同盘不同消息，再让两个守卫同时成立，均拒绝|
|5|开局 P.setup|BTX 与 BTX+ 的候选规则 12、13，扣 5 个 Y 后为 7、8 个 X，实取 2。事件 9、11|
|6|开局及局部 P.setup、L.opening|拒绝 MZ+，MZ、AHR、LL 分别计算额外授牌|
|7|局部 Priority.main|一级 k 覆盖二级 k，不影响 w|
|8|负测 P.setup|单本条款范围外|
|9|负测 P.setup|FS 多取 X 报冲突，缺 roster 报缺输入|
|10|合法前缀 FinaleRound.draw|LL 六种分配、重复拒绝、接收者投影|
|11|开局 P.setup、整场 I|非 LL 每种配置 d=0、1 初见和首条边，复算整场|
|12|开局及负测 P.setup|LL 缺省，显式 0 和 1 均冲突|
|13|合法前缀 P.votes、FinaleRound.ordinary|关闭无投票，开放未一致复原、一致进决战|
|14|局部 L.route、整场 I|余轮正和零，失败时续轮或末轮分流|
|15|局部 L.route、DeathFlow.wm|WM 槽 4、5 均耗尽，按 d 选 J 或决战|
|16|局部 L.route|无失败时先取 H 胜，含 WM 槽 4、5|
|17|合法前缀 P.hidden|商议关闭，首人可覆盖 J，次人不可覆盖同侧|
|18|局部 Friendly.refusals|拒绝不耗用，重新声明仍可选，逐席核查|
|19|合法前缀 P.hidden|换配对，仅 J 区分，翻开后四席可分，按原长截回|
|20|局部 L.events、整场 I|MZ 内部 E3，主人公只见自杀位，AI 经公开名取 E8|
|21|局部 L.events|两次替换后指向从者，耗一护仍死一次|
|22|局部 L.events|实发与调用均提交院内全死及主死，分开查登记、返回与公告|
|23|局部 Events.mc、DeathFlow.mc|猎奇先升两格，中断余段，愚者未清|
|24|局部 L.countTest|普通卡上两禁密的 BTX、WM 2、3 三个增量为 1、1、0|
|25|局部 L.events|一尸零密与一尸一密，第二项通过，实体集合不变|
|26|局部 L.countTest|友与不安各一，密零，无视失效，扣实友不扣希望|
|27|局部 L.events|WM 同日预定键，跨轮旧次数 0 与 1，只有首次全死及主死|
|28|局部 L.moves、L.afterMove|零、一、两次分别加 0、1、1，入九以后不补计|
|29|局部 L.opening、整场 I|上轮活友二、上轮死与无上轮分别核实授牌实例|
|30|整场 I、局部 M.friend|亲友死亡续轮、曾公开真亲友、忍者冒称、跨轮加友|
|31|局部 L.lockAndJoint|六枚沟通进入阶段六，B 独胜，终局无边|
|32|整场 I、局部 Finale.run|BTX 首错与 BTX+ 因果残片双解|
|33|整场 I.capture、I.compare|17 条正向及两条结尾，候选关闭后对照独立复算|
|34|负测 B.modules_negative、Casting.matrix|移除 Q1、Q2、Q3 任一条使冻结来源出现差项。另检缺裁定的诊断|
|35|负测 B.modules_negative|删除 +配 后制作、初态、前轮与 +答 均失依据，[核验副本](ReviewConversion.lean)只替换 F2.f₀ 使其不做转换，逐项对比初态、复原、授牌与两种答案|
|36|局部 L.moves、负测 Priority.main|同批记录移动和身份触发，未裁定的同层交集为空并列冲突来源|
|37|负测 SpaceCost.main、局部 Friendly.refusals|纯自动两点环拒绝，有选择的重试保留|

## 附加 9 项

|对应数学号|附加断言|
|---|---|
|5|P.setup 逐席初见。仅 J 看到实际秘密表|
|6|L.opening、Deal.oneDay 核各配置的授牌来源和手中实例|
|7|Priority.main 另对 w 独立取值并旋转条文次序|
|19|P.hidden 同一日志翻开前长度和完整重放的四席观察相同|
|22|L.events 明置两名平民医生、护士及都市 AI|
|24|L.countTest 使用同一名医生与同一组牌，分别换非 WM、槽 2、槽 3|
|26|L.countTest 执行减少提交，筹码原样且消息空|
|29|L.opening 额外核第一轮，按 J 与每名主人公查实际手区|
|36|L.moves 分别代入提线木偶、爱丽丝与童谣，查世界位、死亡集合与希望|

## 引擎 22 项

|号|实际入口和判据|
|---|---|
|1|P.solitary 从 BTX+、BTX、FS 依次取持有者与目标，核零、一、二位同区他人|
|2|B.converted_sites、B.modules_negative 同数学 35，追到复原预写 roleMap 与授牌 prev 读取|
|3|P.setup 同一 FS 制作分别给三种错误|
|4|P.setup 和 I 同数学 11、12|
|5|P.setup 首队长三边，单独公告，自动和 J 代选拒绝|
|6|L.reselect 已锁合法自动，失效后只剩一名仍由队长补选，空消息四席无增量|
|7|FinaleRound.draw 同数学 10|
|8|L.events 医生与从者死，大小姐活，护尽并主死|
|9|events_q3.main 真实三日双临时工，729 个候选保留 81 个，六个来源和私信。Events.permuteSources 逆序复验|
|10|L.countTest 同数学 26|
|11|P.hidden 同数学 17|
|12|Friendly.refusals 同数学 18|
|13|Events.mc 同数学 23|
|14|L.curse 远方回库存、护卫阻死但仍回库存、失败中断不开始取下|
|15|P.hidden 同数学 19|
|16|L.lockAndJoint 两名代理各选四人共 16 组，选定一组后四席分别查收据|
|17|L.events 同数学 27|
|18|L.route 和 I 同数学 14、15、30|
|19|FinaleRound.ordinary、review_flow.duel 核 Q1 和 36 种首答|
|20|I、Finale.llTests 核 LL.C 正误两条结尾与资格公布时点|
|21|I.capture、I.compare 比较单步、自动补步和重放，首条盘面消息篡改定位 FS 第 0 边，即第一条边|
|22|L.negative、B.modules_negative、SpaceCost.main、Friendly.refusals 同数学 3、4、34、37|

## 证据边界

[独立复算记录](independent-9186e1269e.json)含 19 局 1824 步，全部通过。首局盘面及事件篡改定位第 0 和 38 边。[旧路径差分](paths-9186e1269e.json)含 21 局 2065 步，仅作差异定位。[改选抽查](branches-ad24c9679c.json)从 21 路另计 2842 次改选和 7584 个补步，两项相对旧值差均为 0。复跑 `python -B -X utf8 audit/algebra/branches.py` 使用独立构建的 `algebraBranches`。局部样本通过不推出任意局可达或完备。自动段无无限路径、实际可达进展、来源写权限和事件请求的定理分别见 [空间证明](space.md)、[可达性](reachable.md) 和[条目记录](review-modules.md)。
