# 场景执行索引

记录与 [results.md](results.md) 同一轮运行。各行指定测试均已运行。名称不带扩展名，check 和 negative 在 audit，其余在 tests。分类为局部的盘面不主张从初态可达，负测指成功拒绝构造的反例。

## 数学稿

|编号|场景|测试|证据|
|---|---|---|---|
|1|运算只有名称|Counterexamples|负测|
|2|复合定义有效|Batch|局部|
|3|隐藏的死路|Counterexamples、negative|负测|
|4|给定输入后结果有歧义|Counterexamples|负测|
|5|BTX 与 BTX+ 的候选内容|Boundaries|局部及初见|
|6|不自动派生其他组合|Boundaries、Actions、Modules|局部|
|7|仅比较优先级|Algebra、Boundaries|局部|
|8|输入带有未覆盖的单本规则|Counterexamples|负测|
|9|FS 剧本制作|Counterexamples、Config|负测|
|10|LL 私有发牌|Engine、protocol|合法前缀|
|11|八种配置逐一切换|Config、Compare|完整路径|
|12|LL 不接受开关|Config、protocol|制作及负测|
|13|主动放弃剩余轮回|Engine、Compare|合法前缀及整场|
|14|轮回失败与剩余次数|Compare|整场|
|15|WM 提前耗尽|Modules、Boundaries|局部|
|16|轮回胜利优先|Modules|局部|
|17|放牌位置和商议窗口|Prefix、Compare|合法前缀|
|18|被拒绝的友好能力|Routes、Compare|完整路径及重选|
|19|暗牌翻开前后|Prefix|合法前缀|
|20|MZ 伪造事件|Modules、Compare|局部及整场|
|21|两次死亡请求与一枚护卫|Batch|局部|
|22|医院事故的同时结果|Boundaries、Batch|局部|
|23|MC 猎奇杀人中断|Segments|局部|
|24|WM 旧印改变禁止密谋|Actions、Recovery、Routes|局部及多日|
|25|HSA 群众事件|Modules|局部|
|26|希望和绝望并存|Boundaries、Algebra|局部|
|27|WM 灭绝之火的首次判定|Modules|局部|
|28|AHR 当日多次世界移动|Modules|局部|
|29|BTX+ 因果残片|Modules、Compare|局部及整场|
|30|FS 亲友死亡|Modules、Compare|局部及整场|
|31|LL 个人胜利|Boundaries、Modules|局部|
|32|最终决战按配置判定|Compare、Modules|整场|
|33|独立复算整场路径|Compare|独立复算|
|34|仍需人工处理|Counterexamples|负测|
|35|整场路径通过但遗漏条款|negative、Counterexamples|负测|
|36|未决时序|Algebra、Boundaries|局部及负测|
|37|自动处理出现循环|negative、Routes|负测及重试|

## 引擎规格

|编号|场景|测试|证据|
|---|---|---|---|
|1|跨模组共式的代入|check|局部|
|2|整场结果正确但分支缺失|negative、Counterexamples|负测|
|3|同一制作表的三种错误|Counterexamples|负测|
|4|公开开关与专属流程|Boundaries、Compare|初见及整场|
|5|开局分支与逐步展开|Engine、Counterexamples、Compare|合法前缀|
|6|玩家选项与自动步骤|Boundaries、Engine|局部|
|7|LL 的六条随机边|Engine、protocol|合法前缀|
|8|医院事故叠加替死|Batch|局部|
|9|同批移动的参数约束|Algebra、Prefix|局部及三日前缀|
|10|有效值与实际移除|Boundaries|局部|
|11|商议结束后的暗置|Prefix、Routes|合法前缀|
|12|被拒绝的友好能力|Routes、Compare|整场|
|13|猎奇杀人中断|Segments|局部|
|14|远方的诅咒|Segments|局部|
|15|揭示不回写过去|Prefix|合法前缀|
|16|同时输入分别保密|Boundaries|局部|
|17|当前盘相同但历史不同|Modules|局部|
|18|失败后分流|Compare、Boundaries|整场及局部|
|19|开局直接进入决战|Modules、Engine|前缀及局部|
|20|LL 的两种结尾|Compare、Modules|整场及局部|
|21|重放与分支展开对照|Compare|整场及负测|
|22|故意构造的失败样本|negative、Routes、Counterexamples|负测及重试|

## 数学稿九项补充

5 的逐席初见由 Boundaries 和 Compare 检查。6 的扩展手牌见 Actions 与整场的手牌差分。7 的独立命题 w、22 的两平民事故和调用、26 的实际减友、36 的三身份均在 Boundaries。19 的截回在 Prefix。24 的 BTX、WM 槽 2 和槽 3 在 Actions，连续两日禁密在 Routes。29 的首轮和前轮代入在 Modules。

自动环副本在轮前返回同一控制状态，由 expand 发现。空域副本破坏成员等价证明。Counterexamples 还把同一自动标签和不同消息或后继并列，验证有限关系检查器拒绝它们。合法关系仍由 Lean 的 step 生成。删除 +配 的测试包括检查清单缺项和直接删除程序转换分支，依赖检查另从 roleAt、correct、questionKeys、openingRequests、grants 和 fails 反查 originalRole。
