# 旧候选的执行入口与迁移去向

[ADR-007](../../../../docs/architecture/decisions/007-rule-algebra.md) 的实施清单，任务 1.3。以 [locked.zip](locked.zip) 内的旧程序为准。根目录运行 `python -B lean/audit/algebra/baseline_routes.py`。按旧文件和行号查[声明与使用点](locations.tsv)，用第 4 列行号查[迁移去向](routes.tsv)及验收任务。反查按该列筛选。组的起点是表中给定的声明行，终点是下一组之前或文件尾。

目录涵盖 Main、Adapter 和全部 27 个 Model 子模块。713 条显式声明含 364 条常量。另列 1675 处续点、记录读写、文字匹配、分派、排序和优化线索。定位器只在已冻结源码中帮助跳转，不计入任何新语义、绑定或运行见证。类型派生的编解码实例与所在类型同审。表内“通用”仅指预期由与配置无关的操作承担的部分，其业务约束一律进入规则数据。多项共用一段时列出主验收任务，最终还需通过第 7、8 组。

## 逐个协议入口

|旧 handle 的 op|旧入口|新语义或保留边界|
|---|---|---|
|solitude|forcedKiller|用强制阶段同一个独处式，带作用域、持有者和活卡列表，不按作用域找函数|
|compatible|compatible|同批直接移动的 Q3 表达，复用于联合域和提交|
|validate|Wire.decode、validate|传输层只解码类型和字段是否提供。D、LL 禁给 d（含 null）、槽位及各配置检查在制作表达|
|initialize|initializeGame|复用制作校验，成功后才求初态与初见，失败不分配句柄|
|enabled|instruction、discussion、labels|从正规形导出原始合法域、控制组和商议权。有效域核验独立取同一表达的筛选判据|
|domain|instruction、grid|同一域的因子视图。保留 hands 和 positions 的协议顺序|
|page|Instruction.page|按通用域索引切片，不生成后继|
|step|requestLabel、step|保留规范编码检查，按标签成员关系绑定环境求值，一次生成状态及受众消息|
|successors|successors|只对页内标签做同一单步，保持源句柄|
|observe|observe|从初见和合法历史前缀按席投影，受众不由适配层补写|
|state|toJson State|兼容投影完整内部历史，含冻结、续栈、真实槽与记录，禁止以兼容 Job 文本反驱动模型|
|outcome|outcome|复用终局表达，只有终局返回胜者|
|replay|replay|原始显式标签逐个代入，保留空输出和重复声明，定位第一处非法后缀|
|expand|expand|统一单步补自动标签，证明实际自动边下降并与显式重放对应|

## 回调与按名读写

|旧位置|承载的语义|迁移|
|---|---|---|
|Plan.Instruction、Live|auto 的 Unit、pick/grid 的 Value、power 的定长词、draw 的排列映射到 Change|分别用无参、选择分量或抽取结果绑定词法环境，调用静态地址。Change 拆成受限写、控制续点和受众消息|
|Control.choose、frames、Round.immediate|传入 run 或 onCommit。可内联无须再选参的死时后续|显式非空域与静态尾栈。内联表达仍计入本步代价，后续冻结批另步提交|
|Joint.options、joint、EventFlow.sharedMoves、Plan.sliceBy|目标映射、整组参数、目的地函数和下标回调|改用绑定子式、坐标等式、有限积与索引，重复目标回填全部原始来源，外部不得传函数|
|Batch.Bag、bag|从效果到数量的函数|有类型有限袋，取项重数用自然数累加。保重后再按规则写单一字段|
|Control.Core.past、Friendly.Core.times、Ending.Core.occurred、FriendFlow.finishUse、EventFlow.phenomenon|按名称、实参位置、轮、日、阶段及日志切片读取|有类型记录列和显式时间窗口。发生按预定实例计数，完成与拒绝、公开差分与重复公告各有独立条件|
|文字拼接及缺省|姓名、序号、条目号、`#` 尸体号、`;` 分隔的多来源参数、`getD first` 等|分离对象键、带来源编号的虚物和积参数。仅在协议投影编码，缺省分为规则显式缺省与无效输入，不将非法选择代为首项|

旧 `Control.Core.write` 的逐分支去向如下。所有变更均需按时间与字段范围申请写权限，历史与冻结快照不可覆写。

|旧任务名|受限表达|
|---|---|
|移交EX|按实际编号替换附着目标|
|移动原点|移动前写本批原点覆盖，提交后清空|
|附着|由已用序号取新鲜编号后追加|
|世界移动|记录独立实际动作，另按 AHR “当日发生过”读取日槽条件|
|授牌|登记下一轮第一日发牌前的请求，按到期先取出|
|封锁|追加每次公开公告，活跃集合与跨日到期分开|
|立即结束|登记本日事件尾的待办|
|主死|登记本日日末的待办，不能自行同刻再排|
|揭示密钥|前两轮按次日与末日界限分别记限牌日和日末待办|
|取消禁行|本日许可集合插入对象，单独核对封锁与当日锁|
|保护|本日保护集合插入对象|
|军人|设置本日主人公保护|
|移除|位置改为移除，HSA 同时更新附着去向，不标为死亡|
|回手|只改对应持有者、牌种、序号的已用实例，不能取除外|
|其余名称与参数不匹配|取消通配写。禁事件、禁附着、无目标、廷达罗斯、次日禁移及普通揭示分别声明只追加记录。未登记名称或参数类型错误直接拒绝规则包|

其余显式追加点包括 `record` 的登场、替换 Y、发生、移动、槽上升、死亡、死时、声明、拒绝、沟通、密钥、轮末失败、完成、事件完成、轮初完成、友好完成及中断。旧“死时”用字符串拼装子批载荷，改为批前持有者和能力快照。死亡和移动的实绩、真实槽与升槽历史不可被重试比较值替换。

## 阶段和专用优化

按 [原轮内指令](../../../Model/Frames.lean) 的每个分支保留数学步边界。以下箭头描述阶段图，表中并列项仍按原条件进入或跳过。

|旧分派|新表达连接|
|---|---|
|Engine.instruction|leader → before → henchman 或 letters 或 discuss → reset 或 prepare。active 解释续栈。prepare → answer → judge → answer 或 finish，无题直接 finish|
|ActionOp|openingForced → exitStep → openingMenu，结束后 appear → morning → startPlay → place（J 与三席）→ flip → directions → cult → increase → decrease → collect|
|PhaseOp、optional|5、6 各有 forced → exitStep → optional。声明返同阶段，结束进入下一入口。7 后 rotate → dusk → 可选 detach 与步骤尾 → forced → 步骤尾 → optional → 阶段 9 末检查 → nextDay 或轮末。death 与 world 按来处返回|
|FriendOp、FollowOp|refuse → use → next 与 finishUse，拒绝回原选择点。delegate、invoke、revive、meter、publish、ninja、transfer 依各段重读参数。wizard 作为完成后选择|
|EventOp|event → area 或 effect → 余段 → phenomenon → 步骤尾 → endEvent → 步骤尾 → toRotation。AI 静态调用效果体，跳过发生及真实完成记录|
|Frame|run、submit、tail、resumeAt、completed 分别降到地址求值、原子提交、来源尾、余段检查、完成后续。post、corpse 单独保留触发和余段；中断只丢未执行部分|
|EndOp|loopEnd → reward → snapshot → branch，转下轮、准备、deduction 或终局。C 的整组答案判定后再分流|

- grid 的组合 × 单射保留因子与行优先顺序。power 的按位取余用于一般定长词。分页等价须覆盖空词和超机器字长索引。
- EventFlow 中的单来源或同区双孤守改为一般共享坐标。先按目标首次出现顺序列出自变量，求相容元组，再按各来源原次序还原每份请求、选择和私信。异区仍按约束求交。用 729 候选、81 相容后继及 26 目标首末页复验。
- Round 的两处内联分别是无选择死亡后续和仅一项完成触发。改成显式同一步组合。保留死亡后的独立提交，验证不漏来源、不新增日志步且代价包含内联体。
- 旧 Program.weight、Frame.weight 和日末预留数只作差异线索。新秩由调用、触发、遍历上界和外层阶段推导，不能以 expand 报错代替下降。

## 隐式优先级

|旧位置|待从控制流拆出的条件|
|---|---|
|Config、Wire|制作范围、缺项、D 与附参冲突、未定诊断顺序。来源合并另按 wiki、lloyd、ricardo，与局内六层分开|
|Algebra.currentRole、traits、Control.skills|表里、实际替换、身份条件、临时能力、纸老虎、密钥、绝望、傀儡、希望对拒绝权的影响|
|Algebra.permitted、movementOptions|直接指定先判相容，再按原点、封锁、禁移、取消禁行及特准去向求实际位置，最后从者跟随|
|Actions.axes、counters、Recovery|禁止、MZ 方向例外、WM 旧印、邪教徒、旅者、希望多张转换和单张除外，作用键与回收键分开|
|Batch|不死、护卫消耗、从者替代、军人防止、移除不可复活。先冻结可用量，独立检查多目标资源和全局护卫|
|Friendly、FriendFlow|授权、内调、禁止拒绝、必定拒绝、可选拒绝、首次或限次完成。响应与重试不得共用判据|
|Incidents|未发生条件、强制发生、按密谋或友好等替换判定值、阈值修正、真实和公开名称、黑猫及教主、双胞胎和虚位|
|Engine.step、Panel|公开键排序、通常先盘面后附带私信、C 推理/事件/终局先公告。隐藏身份、暗置与幕后来源不能改变无权席位看到的差分|
|Round、Frames、Phases、Ending|批完成与有余段中断、即时后续、到期、锁胜、提前轮末、日末最终发狂和轮末独立失败分流|

这些位置只指出旧代码含有先后判断。逐键判断适用层、同层例外、可加请求或相容交集后再进入新表达。旧分支排列没有规则效力。同层强制互斥而无明文例外时输出冲突证据并拒绝验收。
