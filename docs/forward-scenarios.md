# 正向引擎场景核对

运行 `python -B -m verification.scenarios`，通过 90 项测试及[逐步复算](forward-replay.md)。短名 `engine.ll` 指 tests/test_engine.py 中的 test_ll。实际栏仅在所列断言全部执行通过后给出。负测符合指成功检出预定错误。

## 数学场景及补充代入

|号|场景|输入类型|预期|实际|证据|
|---|---|---|---|---|---|
|1|运算只有名称|负测|删去死亡定义，医院事故的直接边失去目标，拒绝|符合|structure.missing structure.boundary|
|2|复合定义有效|局部|请求袋经保护、替代得到死亡集合，主死与保护消耗分别记录|符合|algebra.hospital frontiers.hospital_visible|
|3|隐藏的死路|负测|无胜者且 Pick 域为空，进展性失败|符合|engine.negative|
|4|给定输入后结果有歧义|负测|同一 τ 的纤维含两后继或同后继两输出，均失败|符合|engine.negative|
|5|BTX 与 BTX+ 的候选内容|开局|X 候选7→8，每局取2，事件9→11，隐藏所选|符合|values.tables frontiers.scope|
|6|不自动派生其他组合|开局及负测|MZ+ 在范围外，MZ 不授新牌，AHR/LL 只取本地授牌项|符合|frontiers.scope|
|7|仅比较优先级|局部|一级覆盖二级的 k，保留 w|符合|algebra.priority|
|8|输入带有未覆盖的单本规则|负测|输入含单本特规返回范围外|符合|config.diagnostics|
|9|FS 剧本制作|负测|FS 取2条 X 冲突，缺秘密表返回缺输入|符合|config.diagnostics|
|10|LL 私有发牌|合法前缀|3×2×1=6，J 无分配增量|符合|engine.ll|
|11|八种配置逐一切换|开局|八行各给两值，公开不改写|符合|config.opening paths.replay|
|12|LL 不接受开关|开局及负测|0、1 都不适用；无字段方可进入 LL|符合|config.opening|
|13|主动放弃剩余轮回|合法路径|仅开放且一致进入，未一致继续，关闭无放弃项。入口后题域另见 Q1|符合|ending.q1 paths.replay|
|14|轮回失败与剩余次数|整场及局部|剩余正数且无跳转则继续；零且失败时依 d 分流|符合|paths.replay ending.exit|
|15|WM 提前耗尽|局部|WM 失败且 x=4 令剩余归零，d=0 判 J 胜，d=1 进入|符合|ending.exit|
|16|轮回胜利优先|局部|未败时先判 H 胜|符合|ending.exit|
|17|放牌位置和商议窗口|合法前缀|窗口关闭；甲可乙不可，均不见他人暗面|符合|actions.day|
|18|被拒绝的友好能力|局部|拒绝后共享限次0，公告不含拒绝原因|符合|interactions.refuse_and_retry|
|19|暗牌翻开前后|合法前缀|暗置只见背，翻开见面，前缀投影不改|符合|frontiers.actual_flip|
|20|MZ 伪造事件|整场及局部|内部登记 E3，只报 w 与现象，AI 另查 w|符合|modules.mz paths.replay|
|21|两次死亡请求与一枚护卫|局部|rᵥ=2−1=1，一次实际死亡|符合|algebra.hospital frontiers.guard_twice|
|22|医院事故的同时结果|局部|取通常医院事故效果，密2 时院内全部与主死同批，强制后转轮末|符合|interactions.call|
|23|MC 猎奇杀人中断|局部|发生1，槽2，事件完成0，不清愚者不安|符合|interactions.hunt|
|24|WM 旧印改变禁止密谋|局部|两张禁密时 BTX、WM 槽2、槽3 的密增依次1,1,0|符合|actions.bans|
|25|HSA 群众事件|局部|一尸一密达到2，未创建新卡|符合|interactions.hsa|
|26|希望和绝望并存|局部|友1不安1密0，无无视，减友不扣希|符合|algebra.counts|
|27|WM 灭绝之火的首次判定|局部|同日键局次数0或1，后继不同|符合|interactions.wm|
|28|AHR 当日多次世界移动|局部|零、一、两次移动在日末入口加0,1,1|符合|interactions.ahr|
|29|BTX+ 因果残片|整场及局部|prev 活且友2，H 各获一张希望，首轮无此来源|符合|interactions.fragment paths.replay|
|30|FS 亲友死亡|整场|揭医亲友并败，继轮保留揭露，胜者未定|符合|paths.replay|
|31|LL 个人胜利|局部|阶段5末已有6沟通，阶段6入口 p_B 在背叛集则独胜，终局无边|符合|interactions.ll_lock|
|32|最终决战按配置判定|整场|BTX 首错 J 胜；BTX+ 女答平民仍判对|符合|paths.replay|
|33|独立复算整场路径|整场|两组分别复算10局和7局，另验两个结尾，复核后无差异|符合|paths.replay verification.replay|
|34|仍需人工处理|负测|去掉任一裁定可恢复需补判的反例，拒绝该缺项版本。当前三项均有定值|符合|structure.missing config.diagnostics|
|35|整场路径通过但遗漏条款|负测|删除 +配 能回查初态与答案缺参|符合|structure.missing|
|36|未决时序|局部及负测|对实际写集证明移动与身份后续同点合并；若构造相交且未定的同层写则 G1 拒绝|符合|interactions.ahr algebra.priority|
|37|自动处理出现循环|负测及重试|两点纯自动环有无限路径，拒绝；有选择标签的重试不构成反例|符合|engine.negative interactions.refuse_and_retry|

## 本次引擎规格

|号|场景|输入类型|预期|实际|证据|
|---|---|---|---|---|---|
|1|跨模组共式的代入|局部|按 BTX+.I9、BTX.I8、FS.I6 依次展开，三个调用者均执行独处杀害|符合|structure.real|
|2|整场结果正确但分支缺失|负测|删除 +配 时制作、初态、前轮读取及 +答 均报告依赖缺失|符合|structure.missing|
|3|同一制作表的三种错误|负测|多选 X 冲突、缺秘密表缺输入、单本特规范围外|符合|config.diagnostics|
|4|公开开关与专属流程|开局及负测|八种开关公开且固定，LL 无开关，秘密表仅给 J|符合|config.opening paths.replay|
|5|开局分支与逐步展开|合法前缀|首队长恰三条边，单独公开队长，拒绝 J 代选和自动输入|符合|engine.opening|
|6|玩家选项与自动步骤|局部|单目标补选仍由玩家指定，已锁定且合法则自动，空消息不增加观察|符合|frontiers.reselect combine.parameters|
|7|LL 的六条随机边|合法前缀|六个双射，重复字母非法，只有接收者可见|符合|engine.ll|
|8|医院事故叠加替死|局部|护卫耗尽，医生和从者死，大小姐活，主死同批|符合|algebra.hospital frontiers.hospital_visible|
|9|同批移动的参数约束|合法前缀及局部|729 个元组中保留 81 个，禁行仍分别保留来源|符合|multiday.audit_q3 algebra.move|
|10|有效值与实际移除|局部|有效量为 1、1、0，移除无实友不产生公告|符合|algebra.counts|
|11|商议结束后的暗置|合法前缀|主人公可覆盖 J 的位置，不能覆盖同侧，商议关闭|符合|actions.day|
|12|被拒绝的友好能力|局部|拒绝不记完成，返回域仍可选|符合|interactions.refuse_and_retry|
|13|猎奇杀人中断|局部|槽为二，发生一次，无完成，不清不安|符合|interactions.hunt|
|14|远方的诅咒|局部|取下后回库存，护卫不阻止取下，立即结束则不开始取下|符合|interactions.curse|
|15|揭示不回写过去|合法前缀|暗置仅原主区分，翻开四席区分，截回恢复|符合|frontiers.actual_flip|
|16|同时输入分别保密|局部|两个代理选择只向各自席位投影|符合|frontiers.joint_event combine.parameters|
|17|当前盘相同但历史不同|局部|首次全死及主死，已有发生史不重复|符合|interactions.wm|
|18|失败后分流|整场及局部|FS 续轮，WM 槽四依开关分流|符合|paths.replay ending.exit|
|19|开局直接进入决战|合法路径|首轮未登场亦有四键 36 项，首答错误 J 胜|符合|ending.q1 frontiers.exhaust|
|20|LL 的两种结尾|整场|C 对则 2 胜，错才公开资格，0 与 1 胜|符合|paths.replay ending.ll_answer verification.replay|
|21|重放与分支展开对照|整场|19 局逐步一致，篡改首步消息定位到 FS 第一条边|符合|paths.replay verification.replay evidence.transcript_difference|
|22|故意构造的失败样本|负测及重试|空域、多结果、裁定缺项和纯自动环被拒绝，合法重试保留|符合|engine.negative structure.missing interactions.refuse_and_retry|

补充条件已列入对应行，包括 5 的逐席初见、6 的扩展手牌、7 的独立命题、19 的前缀截回、22 的两名平民、24 的三个槽代入、26 的实际减友、29 的首轮和 36 的三个身份。
