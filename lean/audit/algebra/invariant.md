# 全域归纳对象与局部反例

13:46 核对 [F8](../../../docs/math/foundation/state.md) 和 [Invariant](../../Rules/Invariant.lean)。复跑 `lake build Rules.Invariant`。真实 [Machine.Reach](../../Calculus/Machine.lean) 从唯一 start 和每个原始 step 的成功输出生成，不要求 H、Ready、次数界或选择策略。H 没有引入初态求值、正规化、成功后继或可达谓词。时间点的类型完整由 Safety.Complete 表达，字段的实际取值域另外约束。尚未证明从每个合法制作建立且保持 H。

|F8 投影|行条件与加强项|
|---|---|
|类型与未激活量|Complete 覆盖当前、冻结及每条既有记录。Inactive 规定 LL 标志与槽缺省。|
|位置、死者与对象键|Position 把临时工衍生卡加入实体域，要求在场位置单值、对象有身份、死亡引用已入场。|
|实物|Stock 限定六类及卡或版图，版图只有密至多 3，护合计至多 1。|
|牌区与放置快照|DealState 约束单值、牌组与序号、落点属于置牌时同实例的许可列表、双方分别互斥。Reserves 另约束放置顺序对应席的手牌和可用版图数。|
|LL、时间、结束|Letters 是空或三字母置换，Clock 约束轮日和首次商议零日。Cursor 的 finish 构造自带非空胜方且无栈，live 自带首工作，CursorValid 约束锁胜兑现与每个地址，Tail 单列决战题、待判断及推理。|
|控制、历史与提交|StageBounds 以每个事件的实际段数限制段号，黑猫空段另有值。PriorOnly 对每个历史下标约束事件起点，used 无重。Pending 限定同批目的地与来源。Tape 逐步追加带真实标签形状的图边，保留全部前缀。|

旧反例核对。空手进入后手放置与 Reserves 冲突，placement_not_empty 对 1 和 3 张两种要求均推出非空；具体张数还须自发牌和回收在前驱图上推导。第二例自动退出后成为 active 空栈，在 Cursor 类型中没有这种值。空尾弹出不能构造合法边，删除有名续点则违背 no_missing_exit，前驱的目标地址须由 verifyNode.destination 审核。旧反例首日志自动也不满足从首队长出发的 Tape。全称 typed_tape 仅以初行类型和实际初始构造推导类型与图路径，未将其当成整套 H。

## 实际运行对照

在 lean 目录执行 `lake build algebra` 后 `python -B audit/algebra/cycle_check.py`。两套进程独立起局并各取页首，H 选择同号禁止密谋。FS 两日 99 步，13:36 初跑及 13:46 接入友好、九强制与完整事件目录后复跑，均为标签、阶段、轮日、每步消息、四席初见与观察、胜方零差异。13:37 初版加 --replay，显式重放全状态一致，补步报拒绝判定未知依赖。待最终图再次运行。此对照不作为独立手算预期。候选状态字段仍为新行格式。


13:52:59 复跑 `lake build algebra`、以 UTF-8 行输入 `{"op":"audit"}`、`python -B audit/algebra/cycle_check.py --replay`。实际图 199 节点、294 根，静态检查和自动证书通过。拒绝→友好发动的地址已接入，妹妹返回分开表示，事件有限段按配方推导上界。两日 99 步、6 次 H 明置禁密均成功，四席与原规则一致。来自原始标签串的重放、仅从选择与抽取补齐的串、显式单步三者的完整事件序列与终态相同。此处未核对所有可选分支。

## 初行与制作字段

14:36:34 运行 `lake build Rules.Fixed Rules.FinaleCost`。在 [Fixed](../../Rules/Fixed.lean) 中，compatibleRow 的域、逐字段类型与规范性由 parse_iff、legal_iff 获得，常量初值对完整实装表以 V.valid 方程归约。字段布局与 seed、extra 拼接相同，初始写入的 install_covers 仅要求当前行有值，不要求初始冻结行凭空满足同样布局。初始化成功后 snapshot 的冻结行定义为当前行。initial_full 和 reachable_layout 已由真实程序初态及 Reach 推出全部当前、冻结、历史类型完整和 Tape；config_at_reach 从 Flow.fieldsFor 和 install_frame 推出任意初始制作字段恒定，decision_switch 明列配置名、d、是否提供。三者与自动下降 #print axioms 均为 propext、Classical.choice、Quot.sound。尚待对每份合法制作证明初始化一定成功，及 Inv 其余值约束、动态进展与终止。

## 整机检查与初始化进展

- [Certificate](../../Rules/Certificate.lean) 将原检查分成连续的根切片，逐项仍用同一 checkOne 和含完整余库的实参。slice_ok 把当前段合到余库，nodes_ok 对实际节点逐项使用原 verifyNode。same_infer、same_check 证明两时点的 grant 函数相同就可共用库类型检查，所有时点的可读性分别由预算表导出。权限证明不会消去实际写检查。verified 把这些结论还原为原 Machine.verify。
- [Certified](../../Rules/Certified.lean) 由 Lean 内核以原装配每 8 个根或节点为一段，38 段公式、33 段节点。最后空尾靠定义等式，多出未核验条目则无法通过。15:06:36 前一版 258 节点、297 根、129 时点的整机证书通过。随后移除了多出的 AI 步并调整友好守卫，旧证书不用于该版验收。
- [Initialize](../../Rules/Initialize.lean) 15:10:10 已证：只需要该库通过静态类型检查和 F2 合法，就能建立实际初行、空日志和首队长。initial_roots 对 meter、territory、roleMap 的实际调用及写入权限由内核归约；prepare_total 使每个写入值满足原声明，install_total 推出安装可行。开局在安装发生前以相同的制作加全初值作 now 和 frozen，历史全空，与后续 Machine.snapshot 的冻结约定一致。先前版本 frozen 置空，现已消除初态读视图的缺省，须用新版复测。第一次具体化等式化简深度失败，在同一开局式中先对任意程序证明 init_equation 再代入，原深度成功。


## 普通决战

在 lean 目录执行 `lake build Rules.AnswerRank`。16:14:35 [答题进展](../../Rules/ProgressAnswer.lean) 首次编译，16:16:01 [选择](../../Rules/AnswerSelected.lean) 通过，16:17:40 [下降](../../Rules/AnswerRank.lean) 单文件核验。与同批拒绝记录修订后的全量重构另列。

- AnswerTable 从实装题键调用证明只读制作字段 m、roster、extra.copy、extra.t，精确保持题列及其顺序。open_eq 用折叠等式将余题解释为去掉已答键。AnswerDomain 从平民种子、追加或维持候选证明身份列非空，再由余题与候选的积证明答题域非空。
- AnswerGuard、AnswerMark、AnswerEdge 逐个核对包含引用余库、写入阶段和守卫的实际边。准备后进入答题时必有题且清空已答。判定能回到答题须答对，判定与记录共用同一公式，当次答案写入已答并且尚有剩余。资格非空由外层分流独立提供。
- 对任意成功答题，菜单成员来自实际余题，后继 answer 与该项一致。到判定时计数不变，回到答题则严格下降，题目比较按完整键，含卡与表里。该项只闭合局部返回，不代表整局终止。

