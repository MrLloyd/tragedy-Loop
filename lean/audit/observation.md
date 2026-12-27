# F4 受众与同批结算

历史储存每个 Entry 的标签、消息和后继 Core，含空消息边和冻结帧。初态由制作表恢复，前缀直接对原日志 take。未用摘要替代历史，因而没有借 F5 删除任何步。

[Observation](../Proof/Observation.lean) 的 step_batch_perm 在任意配置、历史和续栈上，以同一提交帧分别置换 requests 和 moves。展开实际 instruction、step，先用 applied_perm 比较 movementOptions、每来源移动记录和 commit 的结果，再以 triggered_perm 和 submit_instruction_perm 比较死亡后续、写入、私信和跟随分支。结论包括 enabled、每个标签的完整 Except 结果与任意席位、前缀长度的 observe。成功时整个后继相等，所以从那里继续推进也不能区分这两个排列。被置换的是请求袋和同批移动，保留相同选择、来源标识、时点、到期任务、完成项和后续程序。定理不授权交换不同顺序段，也不改写既有日志中的选择标签。

observe_prefix 将实际观察等同于按受众过滤、删去受众、按边连接。observe_after_step 证明合法追加只给旧观察接入本条命中的消息，过去任意前缀不变。以下为消息生成点的人工核对，机器定理不替代受众意图的来源审阅。

|范围|公开|限定席位及检查|
|---|---|---|
|Base、Engine、Plan|公开制作部分、候选表、队长、阶段、作答、判定、资格、复原、终局|first_private 检查非 J 初见。手下初区只给 J。商议只给 H。distribute_private 逐双射证明分配不进 J 观察且每位主人公只得自己的字母|
|Opening、Actions、Panel|授牌公告、盘面差分、暗牌原主和位置、翻开牌面、公开标志|手牌、牌实例编号和暗置映射只给原主。轮初秘密选择只给 J。placed_private、identity_private 分离其他席和 J 的身份信息。panel_delta_perm 保证相同公开映射换序不改变结果。Prefix.py 验证换牌、翻开和截回|
|Joint、Round、Optional、Phases|同批结果公开，不附内部来源|joint 按每一分量的 who 分发选择。感应给队长，邪教和世界移动给 J，任意使用和结束给使用者。Boundaries.agents 验证代理组内互不可见|
|Control、Friendly、FriendFlow|死亡或失败、友好声明及目标、拒绝、揭示、查明当事人和指定 X|幕后效果限 J，跟随选择限 H。友好参数给使用者，拒绝选择给 J，公开拒绝不说明原因。复活、巫师和转附给相应控制者。backstage_private 与 declaration_view 检查过滤。Compare.py 核对 WM 拒绝后的重选|
|Incidents、EventFlow、Ending|事件以公开名报告、无现象、封锁、轮末揭示、C 的整组推理与判定|发生依据和轮末失败依据仅 J。WM 轮末取舍和获得的 X 仅 H。LL 普通资格在准备时公布。独立复算覆盖 MZ 两个开关和 LL 两种结尾|

state、domain、enabled、step、replay、successors 的日志和诊断为内部接口，不是席位接口。协议不提供访问授权层，面向玩家时只可由宿主按席转发 observe 的返回值。
