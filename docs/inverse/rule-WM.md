# WM　槽的当前值、上升史与失败条件

[第五层](joint-rule-pruning.md) · [逐键覆盖](rule-coverage.md) · [Weird Mythology 正文](../../facts/text/modules/f7c96b28229536d3.txt) · [槽与特性](../math/foundation/constants.md#wm) · [同号正向式](../math/forward/modules.md#wm) · [交叉审查](joint-rule-review.md)

## 共同代入

取[原定义](solution-space.md)的任一受限证人 (w,r)。每行以实收 K 中能定位的整步、列、组及盘差为条件，逐一假设可能对齐。按[第四层](joint-pruning-checklist.md)，从该路径取同一制作、触发时刻、批前盘、实参、使用史及出口。下表的 C/O/P/A/E/T 分别代入制作、观察、行动、能力、事件、跨段证明。表中“可”含不发动，条件假或未抵达保留未触发支。选人按[卡式](../math/forward/cards.md)代入，L 是活卡、N 是主体同区活卡、O 是其中他人，位置含获准的视作区。死与主死均指请求，实死先按 [G3](../math/forward/algebra.md) 合并重数、不死、护及从者，主死另扣军人。实死集合才触发死亡能力。同批主死掩盖失败公告时仍登记失败。

在本行条件下，拟删的是不满足必要关系或与 [F4](../math/foundation/state.md) 授权投影冲突的取值续行。若存在此种证人，原边必给出下列一个分支及其后续联立值，反驳无支持或投影冲突。因而只在本次目标内删这一差集。对齐、组合来源和静默停点取并，未覆盖、无从区分或只获局部支持均留原路。以下停止理由仅指该步独立证据已用尽。若 K 还含依赖量的反馈，沿同一历史继续交验，不能把停止处当作命中。

## 槽及发布

[正常复原至出口](../math/forward/flow.md)保留 WM 的槽 x，首轮从 0 起。对相邻提交取 x′=max(0,x+δ)。δ 逐项相加，来源为主人公声明被拒时的 +1、巫师选择升槽、深潜者实死、目击者触发、发现的实际执行和学者后段 ±1。完整槽差可排除不符的同批组合。0→0 也可为截零。本轮上升史取存在 x′>x 的边，复原保留旧值不新计一次。死亡连带、教主重做、双临时工同批按各自触发数计，不能把全部 +1 归给拒绝。

- 首日①且 x≥1，队长可放弃或给一名活卡友+2。用已登场集合筛目标，再检后来发动门槛。私参仅入本人列，单凭没有变化不能断言 x=0。
- 轮末 x≥2，三主人公可共同放弃或取得第一条 X 名称。取得时固定有序第一位，若另有情报商反馈，所报名称须已选且异于声明，可以恰是第一条。联立两次结果再按槽位和揭示筛人。放弃不会排除任一顺序。
- ④取当时 x≥3 的旧印，按 I12 重验禁密。⑥拒绝不记接受次数，升槽后可重试。一次 2→3 能改变下一次④，学者随后 3→2 即撤旧印，R5 上升记录仍在。槽绝非角色实绝望枚数。
- ⑨正常走到最后才以当时 x≥4 请求主死。轮末合并所有失败条件，再按 [G11](../math/forward/flow.md) 分流。成功仍 H 胜，失败且 x≥4 才抹去余轮，其余失败看真实余轮。无余轮按公开 d 取直接 J 胜或决战入口。商议 d=1 一致放弃另可提前进入。故入口不能单证槽高，军人保护也不消去独立失败。

## 主副线（12）

按 [F2](../math/foundation/config.md) 选一 Y、两条有序不同 X。每行槽先相加再截顶，普通槽逐卡占用，保留共同来源，局外人和模仿犯按本人另检。原 Y 给槽。轮末用本轮有效 Y 判败（仅 R11 达到替换条件时改用 Y′），若已证需由该 Y 单独解释失败才可反取其真值，确认成功则全部失败条件须假。

|原键|条款与来源|制作增量|分支及直接限制|接续推导与停止理由|撤前提复核|正向与证明|
|---|---|---|---|---|---|---|
|WM.R1|<a id="R1"></a>外神合唱曲 [原文 825f19cc6864b5ce](../../facts/data/rules/825f19cc6864b5ce.json)|Y 关键人物①、祭品①、永生者①|有效 Y 为本条时，末盘有至少五名活卡各 P≥1 则败|若仅本因可致败，至少五张须同时活且够密。沿 I2、I9、牌、事件及实物转移追到各卡，来源不唯一止|尸体、实密被希望抵消均不能凑数。R11 可只借谓词|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [T](joint-rule-pruning.md#T)|
|WM.R2|<a id="R2"></a>巨大定时炸弹Y [原文 5037d68864bcaee3](../../facts/data/rules/5037d68864bcaee3.json)|Y 魔女①、深潜者①|末存在制作魔女的本轮初区版图密≥2 则败|需要此因时把魔女制作域与够密初区取交，再验交内卡能否共占槽。多个初区同解则留|未登场仍有初区。手下逐轮取，远方无版图。R11 借本式也可能没有魔女|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [T](joint-rule-pruning.md#T)|
|WM.R3|<a id="R3"></a>染血的仪式 [原文 855013a62c19069c](../../facts/data/rules/855013a62c19069c.json)|Y 魔女①、永生者①|末在场尸数≥x 则败|若成功必有尸数<x，故 x=0 立刻冲突。再以死亡、复活和升降槽路径检末值，人数足不定死因|复活会降尸数。先前达到不锁定，未入轮末不倒用|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [T](joint-rule-pruning.md#T)|
|WM.R4|<a id="R4"></a>达贡的福音书 [原文 81a6fafff333cd2a](../../facts/data/rules/81a6fafff333cd2a.json)|Y 关键人物①、邪教徒①、深潜者①|末神社密≥x 则败|神社上限3，故 x≥4 排除仅靠本因的解释。追 E10、E4、黑猫、行动、⑤增密及⑥增减密，净值相同止|x=0 条件恒真。神社角色的密不入版图|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P) [T](joint-rule-pruning.md#T)|
|WM.R5|<a id="R5"></a>黄衣之王 [原文 1dd60cb9e3c7cbf7](../../facts/data/rules/1dd60cb9e3c7cbf7.json)|Y 祭品①、邪教徒①|本轮曾有一次槽值上升则末败|若已知成功，排除当轮有效本条且有拒绝等实升边的支。追至升降史，末值不能分出来源|上轮升槽不算。学者降回原值不撤史|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [T](joint-rule-pruning.md#T)|
|WM.R6|<a id="R6"></a>伊斯之伟大种族 [原文 d1548125354c6074](../../facts/data/rules/d1548125354c6074.json)|X 杀人狂①、时间旅者①|效果栏空，仅供两槽|用实死排当前 I6，再把 I7 放入⑨同区强制检验。多个配法同观则不再据空栏删|局外人可另供非自带身份。杀人狂也来自 R7|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.R7|<a id="R7"></a>抗争者 [原文 3d3febd49294f432](../../facts/data/rules/3d3febd49294f432.json)|X 传谣人①、巫师①、杀人狂①|效果栏空，三种普通槽并入|与 R8 共选仍只有一个普通 I4，揭示后缩小其他卡的槽域，再查 I7 和 I1 同时可配性。截顶不分谁贡献|复制者可额外揭为巫师，不能按两普通槽计|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.R8|<a id="R8"></a>无貌之神 [原文 489d65c951a22237](../../facts/data/rules/489d65c951a22237.json)|X 巫师①、无面者①|效果栏空，加入 I4 与 I5|已定位为巫师后处理的揭示限 I4，I5 再随槽选能力。若没有可定位的揭示时点，保留未用及中断支|没有揭示不反证选线。I5 能力随 x 改变|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.R9|<a id="R9"></a>流言四起 [原文 9089efdca22fc819](../../facts/data/rules/9089efdca22fc819.json)|X 传谣人①|⑤可选任一版图密+1，本规则轮限一|若所有同观来源均须本条，反查本轮已用即冲突。还须查 I9、I5 的位置、卡面与实物上限，同观则留各自余次|满版仍可耗而静默。换轮可再用|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|WM.R10|<a id="R10"></a>深渊之都的私语 [原文 e6050d8d62682379](../../facts/data/rules/e6050d8d62682379.json)|X 深潜者①、偏执狂①|当选则每个当前 I2 都有 I3 死时能力|该偏执狂若实死必登记失败。已见正常继续且无相容中断时排除该合取，剩余死亡来源可并存|只授能力，揭示仍为 I2。护或替死时无本人触发|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|WM.R11|<a id="R11"></a>疯狂的真相 [原文 82a2aaf3c6d55784](../../facts/data/rules/82a2aaf3c6d55784.json)|X 偏执狂①|制作须有情报商，另给不同 Y′。轮初 x≥2 才改用 Y′ 失败条件|同一 Y′ 跨轮取交，逐轮按启动值和失败反馈限制，再检原槽。余下相同判定的 Y′ 并存|中途升至2不替换，降低也不撤销。借 R1 不增祭品槽|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [T](joint-rule-pruning.md#T)|
|WM.R12|<a id="R12"></a>见证恐惧 [原文 e72e87614b0af55a](../../facts/data/rules/e72e87614b0af55a.json)|X 传谣人①、目击者①|效果栏空，I1 截顶并增 I10|追 I10 的不安来源至⑤及⑦，再核⑨同批槽差。若未到⑨，只留触发条件不判升槽|无升槽可因不够4或提前结束，不能否认选线|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|

## 身份（13）

每行上限只限普通制作。当前身份用 [G2](../math/forward/algebra.md) 重取，临时工在局内先作平民，衍生卡取原配。友好发动先检 G7，⑤仅有效无视者的医生① F≥2 或上位存在① F≥1 获特许，⑥队长按表定门槛检 F，妹妹内调另算。印刷无视类在固定槽制作时排除妹妹，局内实绝望附必定，实希望最后清全部无视。故有拒绝须满足 G7 可拒且有有效无视，未拒可来自普通无视选择接受、无有效无视或明确豁免。空栏另据[原表与附录对照](../math/coverage/audit.md)。

|原键|条款与来源|普通上限、原特性|分支及直接限制|接续推导与停止理由|撤前提复核|正向与证明|
|---|---|---|---|---|---|---|
|WM.I1|<a id="I1"></a>传谣人 [原文 87ddbe3d1a86cb5c](../../facts/data/identities/87ddbe3d1a86cb5c.json)|① ∅|⑤可选 N 一人不安+1|用本批目标反查起点与存活，再联立 I2 自加、I5 获授、医生等及⑦达限。仍可同观则不认定 I1|无面者也可产同果。未用无盘差|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [E](joint-rule-pruning.md#E)|
|WM.I2|<a id="I2"></a>偏执狂 [原文 7e7d3d495f6a9e39](../../facts/data/identities/7e7d3d495f6a9e39.json)|∞ 必定无视友好|⑤可给自己加密或不安一枚，二选一|同卡同阶段不能单靠这一个能力号各增一次。合并 I1、I5、I9、御神木等，反查 R10 死亡支，余者同观止|另有转移或换阶段可两项均增|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.I3|<a id="I3"></a>关键人物 [原文 598b034586fe404d](../../facts/data/identities/598b034586fe404d.json)|∞ ∅|实死强制败|由实死且已收正常续段反证该处 I3。若只收失败，I2 获授、主死同点和其他死亡须合验，不能定人|军人仅挡主死，同因失败公告可被掩盖|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|WM.I4|<a id="I4"></a>巫师 [原文 d076d32c50552474](../../facts/data/identities/d076d32c50552474.json)|① ∅|末死则败。自身友好走尽、仍活则强制揭示，未结束且未锁才由队长放弃或 x+1|已到后处理而缺必发揭示的支不成立。由揭示验槽，再以队长实收选择和 x 差查 R5、出口及下一轮 R11。职员自揭等另验，单见姓名不定来源|被拒、余段截断、自己实死都不同。末段已致结束仍揭，不能强求放弃回执|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [O](joint-rule-pruning.md#O) [T](joint-rule-pruning.md#T)|
|WM.I5|<a id="I5"></a>无面者 [原文 712479caa1fe8f93](../../facts/data/identities/712479caa1fe8f93.json)|∞ 不死、无视友好|x≤1 取 I1，x≥2 取 I9 的能力，保持不死，印刷无视仍按希望等修正|⑤按当时 x 反查是同区不安还是同区人或版图密，联到 I1、I9 的截顶及 R9 余次。能力相同不定身份|无面者未变为深潜者。不死挡下实死，不能借死亡升槽|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.I6|<a id="I6"></a>时间旅者 [原文 0fdf37f6d533f768](../../facts/data/identities/0fdf37f6d533f768.json)|∞ 不死|④忽略直接给自己的禁友。最终日⑨若 F≤2 可败|实友照增时重查禁友位置、增加量与幻想牌袋，再核 F 及最终日失败。其他失败仍可解释则止|巫师死亡也可致败。版图禁友并非此豁免，低友也可不发动|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|WM.I7|<a id="I7"></a>杀人狂 [原文 9124f417c3ea7fed](../../facts/data/identities/9124f417c3ea7fed.json)|∞ ∅|⑨强制时 O 恰一人则杀该人|若单人必死且无保护、却实收存活，排该位置与 I7 合取。与临时工、I10 同批合袋，再查 I3、I9 触发，死因未报止|O 空或多项无请求。两杀人狂可同批互杀|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.I8|<a id="I8"></a>永生者 [原文 a88159f182a6befc](../../facts/data/identities/a88159f182a6befc.json)|∞ 不死|能力空，仅不死|实死即排当时 I8，缩小 R1/R3 的占槽域。仅存活时可由不死、无请求或保护解释，无单独识别|被选为死亡目标仍合法。无视可从实绝望取得|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|WM.I9|<a id="I9"></a>深潜者 [原文 bafb13e517e76c77](../../facts/data/identities/bafb13e517e76c77.json)|① 无视友好|⑤可给 N 一人或所在版图密+1。实死强制揭并 x+1|以死亡卡和身份消息验实死，升槽并入死时触发批，再验 I5、旧印、R5。仅密增时 R9 或 I5 可同观|大人物、UP主可有其他合法起点。替死只验实际死亡者|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [P](joint-rule-pruning.md#P)|
|WM.I10|<a id="I10"></a>目击者 [原文 b1f8d99a9e64bd59](../../facts/data/identities/b1f8d99a9e64bd59.json)|∞ ∅|⑨强制 U≥4 时同时请求自己死和 x+1|由该批 x 差约束满足阈值的活 I10 数，再验 I7、临时工重叠及后继 I9，不能由死亡数代替触发数|有护仍升槽。同卡两杀只实死一次|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|WM.I11|<a id="I11"></a>祭品 [原文 a757930d06d97350](../../facts/data/identities/a757930d06d97350.json)|∞ 不死|制作必占事件日期。普通判定 U 加 max(0,实密−实希)。⑨ P≥2 且 U≥2 可令活卡全死并主死|用公开日历容量、当事人揭示与⑦判定反查制作，再以全体请求核 I3、I9 和军人。阈值足只给可能|绝望不重复算，AI、E5 按优先式。本卡不死，临时工原卡局内可为平民|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [E](joint-rule-pruning.md#E)|
|WM.I12|<a id="I12"></a>邪教徒 [原文 1c923de7300e8655](../../facts/data/identities/1c923de7300e8655.json)|∞ 必定无视友好|④各可放弃或在一个合法区域忽略非空子集的禁密|从仍有实增且未饱和的对应牌和原本有效的禁令，反查是否有可及 I12 及共同子集。可用多个持有者，覆盖不唯一止|多禁且 x<3 本就无效。大人物只能同次取一个原点|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P)|
|WM.I13|<a id="I13"></a>魔女 [原文 5f47026667c7a802](../../facts/data/identities/5f47026667c7a802.json)|∞ 必定无视友好|能力空，保留必定无视和制作身份|用非豁免接受排当时有效必定，再与 R2 初区和 R3 制作联立。仅拒绝不能定魔女|希望消除无视。I2、I12 或实绝望也可致拒|[式](../math/forward/modules.md#wm) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|

## 事件（11）

逐日按 [F2](../math/foundation/config.md) 和 [G8](../math/forward/flow.md) 取同名同日实例。空日或提前退出无判定。⑦判定时，各轨须活、未被手下禁止且分数达限才通过。E5 先读 P，否则 AI 读实物总数，其余读 U，祭品按 I11 修正，限度取卡值或仙人 X 再作 E9 修正。发生等价于至少一轨通过，未发生须全部不通过。通过只登记一次并报真，未通过报假无效果。效果默认 J，⑥ AI 由队长选公开日期及代参，不登记发生、首发或无现象。真事件黑猫替空，教主重做，双临时工按通过者同段合袋。每一遍重验参数、仙人虚位、跟随及出口。只有实际结清、全程 χ=0 的真实效果才补无现象。未结束转⑦尾及⑧，AI 回友好帧，有要求先清已到强制再转轮末。

|原键|条款与来源|判定与执行|分支及直接限制|接续推导与停止理由|撤前提复核|正向与证明|
|---|---|---|---|---|---|---|
|WM.E1|<a id="E1"></a>不安扩散 [原文 6e0f6f239a2c2f3c](../../facts/data/incidents/6e0f6f239a2c2f3c.json)|通常|先 L 一人不安+2，再 L 中异于前者者密+1|从两段差分反查有序二人，再验 I10、I11 及 R1。多轨目标可重合，不可按净值拆唯一人选|无第二人则跳过，教主重选|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|
|WM.E2|<a id="E2"></a>医院事故 [原文 f2cad97689a31015](../../facts/data/incidents/f2cad97689a31015.json)|通常|医院实密≥1 请求院内活人死，≥2 另主死|已见本段主死须核第二档且未被军人挡。合并从者及护后验死亡、I3、I9 和轮末，仍不知死因止|黑猫替空，院空且仅一密可无现象，不能套 LL 修正|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|WM.E3|<a id="E3"></a>发现 [原文 55291c34be17e47a](../../facts/data/incidents/55291c34be17e47a.json)|通常|正常执行体 x+1|以实际槽差筛执行遍数，再验 R5 及⑨发狂。只见发生时还不能推增幅|黑猫无增，教主可两遍，AI 不计真实发生|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|WM.E4|<a id="E4"></a>失踪 [原文 3190cef688901264](../../facts/data/incidents/3190cef688901264.json)|通常|J 指定一版图移动当事人（调用时由队长指定），再给实际所在版图密+1|用实移、冻结从者和后段所在版图倒查起点与可能目的，再验 R2、R4。相同落点不定参数|原地、受禁均可不动。满版不增，远方无对应版图。与[失踪的跟随上界](rule-BTX+.md#E3)同用 G3、双工及从者轮限，至多自动跟随|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [P](joint-rule-pruning.md#P)|
|WM.E5|<a id="E5"></a>廷达罗斯之嗅 [原文 a53a44f99a6e5e82](../../facts/data/incidents/a53a44f99a6e5e82.json)|密判|执行体记本轮生效位置，以后同轮每个含其他真实发生的⑦尾请求主死|由后续真实发生、到尾及军人状况筛此前生效序，核 AI 提前调用和真事件两路。只见当前发生不得预判后事|本次自身、较早发生和仅调用不充当后继真实发生。黑猫替空不写任务|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|WM.E6|<a id="E6"></a>暴乱 [原文 38189941423ae337](../../facts/data/incidents/38189941423ae337.json)|通常|都市、学校按各自实密≥1 同批杀该区活人|从有实死的批倒查两地阈值、实际与事件视位及从者，再核死亡连带。可同时满足，不能指定单区|一地达标不推另一地。无死可能全被防止|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|WM.E7|<a id="E7"></a>灭绝之火 [原文 2f52abbc953fd963](../../facts/data/incidents/2f52abbc953fd963.json)|局首发|仅真发生且实例局先数 k=0 才请求全死及主死|联立同日同键前轮真发生史，k>0 排此请求。先数相同仍须查替空、军人、各卡实死，新轮盘相同不足|另日同名另计。AI 调用不消耗首次，黑猫真发生已计|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|WM.E8|<a id="E8"></a>疯狂杀人 [原文 b3f917e458adf5c1](../../facts/data/incidents/b3f917e458adf5c1.json)|通常|选 N 一人死，可选本人|从实死反查同区候选和替死，AI 自死还要核巫师揭示是否仍应发生。选人私密同观止|改用谋杀的排己域会漏掉自选|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|
|WM.E9|<a id="E9"></a>送葬 [原文 b3e0d8a13767573f](../../facts/data/incidents/b3e0d8a13767573f.json)|门槛−1|教主门槛减二。队长选 L 一人死|先由真判定筛当事人，再以队长实收组和实死检目标。未获该列时只验实果，不反推选人|教主两遍分组，双临时工同段齐参。选不死仍合法|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [O](joint-rule-pruning.md#O)|
|WM.E10|<a id="E10"></a>邪气污染 [原文 86b44b4131f32f5a](../../facts/data/incidents/86b44b4131f32f5a.json)|通常|神社实密+2，截至3|执行前为0、1、2、3 时增2、2、1、0，再验 R4 及 R2 的初区。满版后无法分出重复增量|神社满时真发生也可无现象，不把增一当仅一枚请求|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [P](joint-rule-pruning.md#P)|
|WM.E11|<a id="E11"></a>集体自杀 [原文 ac9a42d05391d1f6](../../facts/data/incidents/ac9a42d05391d1f6.json)|通常|当事人 P≥1 则杀 N 全体，否则空|以当时有效密及事件位置限定可受杀集合，再验同批替死、I3 与 I9。幸存者不足以确定当事人|祭品不死但能触发，绝望可使零实密者满足|[式](../math/forward/modules.md#wm) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|

## 反向复算

取⑥ AI 巫师合法调用疯狂杀人，确认队长指定了同区关键人物。按 [G7](../math/forward/flow.md) 未拒已登记一次，末段实死使失败成立。AI 仍活且效果走尽，必先揭巫师，不再出现升槽或放弃选择。若护挡下唯一请求，且别无结束要求，则揭后两选皆可。若选 AI 自己并实死，则失去存活前提。三个差集分别由错误的组、缺揭示或错要求反驳，单席未收队长参数须恢复所有相容选人。参见[末段裁定](../math/forward/modules.md#wm)。

再取 I11 的一条候选轨，普通限度2、实不安0、实密1、实希绝均0。一次合法增不安至1若所有旧历史均能解释完整反馈，则本步保留所有旧历史及各自续行。后来实收该轨唯一当事人的通常事件发生，且已证存活、无禁、非 AI、无其他改量，则 I11 得2，普通非 I11 仅1，后者在新目标下无支持。若换 E5，P 仅1，原并计推导停用。若放宽为双临时工，需先排另一轨，不能按一轨推翻全部。

### 执行与生效分开核对

E5 真实通过后，黑猫替空和普通轨登记任务都不改 χ，均须在完整效果后报无现象。举例取次日另一预定 E10 真实发生，神社已满且没有前置结束要求。E10 自身仍报无现象。若只有昨日可能写入 E5 任务、无军人且实收⑧交替，则昨日已生效的解释与⑦尾必主死冲突。若实收⑦尾主死，反查昨日 E5 的实际执行，排单靠黑猫替空。若放宽为当天⑥ AI 已调用 E5，黑猫路线也能由该调用补足任务，调用本身不算一次真实发生。若 E10 未发生或军人保护仍在，则不能由未见主死删掉生效支。上述反查须先对齐⑦尾，事件无现象公告本身还没有提供这一证据。

I10 与 I9 的升槽另分两批。取⑨入口 x=2，恰一名活目击者 U=4 位于学校，都市仅有杀人狂与深潜者两名活卡，杀人狂使用实区。无护、无替死、无其他触发时，强制批两人实死且 x=3，死时批揭深潜者并升至 4。若实收只有一次 2→4 的同批槽差，就不能用这组来源补足。改为深潜者有一护，首批耗护、目击者仍死且 x=3，不再有死时升槽。反之给目击者一护，其不死于该请求但仍升一次，深潜者实死再升一次。两次都升时，若无其他中断且军人未生效，任意段后仍为 4 则发狂主死，轮末失败跳过余轮。只到 3 的支仍须查本轮已上升的 R5 及其他败因，不能由未发狂推出正常胜。

### 双临时工仅一轨通过

取一轮三日、无商议、决战关、队长初为 0。选 R3、R8、R9，依次给职员魔女、男学生永生者、女学生巫师、班长无面者、巫女传谣人。临时工与异界人是平民，只预定第三日 E10，制作当事人为临时工。各卡取[表定初区和限度](../math/foundation/constants.md)。除下列发动外，任意项均不用，正常交替。

1. 首日 J 给临时工密+2、异界人斜移，另放横移于医院。三主人公依次给异界人友+2、临时工不安+1、医院友+1。异界人从神社至都市合法，临时工实物三枚，⑨实死，留有原物。
2. 第二日①临时工？在都市登场。第二日和第三日 J 都在医院、神社、学校分别放横、竖、禁友。当天队长依次是 1、2，分别给异界人友+2、友+1，其余两席各在医院、学校给友+1。同方均异位，首日两张 J 轮限牌均未再用，队长各用自己的牌。版图滤掉这些非密效果。
3. 第三日⑥异界人 F=5，用②复活同区临时工。进入⑦时两卡都活且未禁，均无强制。原卡 U=1 达限1，衍生卡 U=0 未达限3。真实发生只登记一次，神社实密从0到2。由此得到[共式 E](joint-rule-pruning.md#E) 的反例检查。若由发生直接要求两卡都达限，就会删去上述原路径。当天⑨即使原卡可能再死，也不改变现在的通过集。
