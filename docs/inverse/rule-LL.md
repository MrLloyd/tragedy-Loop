# LL　字母、指派与阶段锁胜

[第五层](joint-rule-pruning.md) · [逐键覆盖](rule-coverage.md) · [Last Liar 正文](../../facts/text/modules/07a03c94050c1185.txt) · [槽与特性](../math/foundation/constants.md#ll) · [同号正向式](../math/forward/modules.md#ll) · [交叉审查](joint-rule-review.md)

## 字母、权限与胜者

依据 [F1、F2、F9](../math/foundation/config.md) 固定四席，无通用决战开关，talk=0，仍有轮初商议，轮内禁讨论。按 [F3、F4](../math/foundation/state.md) 对首次正常复原及其后各目标，任取[原定义](solution-space.md)的一对 (w,r)。首轮抽出的 f 仅为此路径的变量，绝不预填制作。每席只收自己的字母，J 无此增量。任一授权集 a 的必要域为

    D = {ABC,ACB,BAC,BCA,CAB,CBA} ∩ ⋂(i∈a) {f : f(i)=K 中该席字母}。

三个字母组成的串按席 0,1,2 排列。单值性保证原路径在每项交内，反向任何保留排列均给出该片段的原字母投影。联合要求 A、A、C 时两席撞 A，D 空。仅 0 席 A 时有 ABC、ACB，若其余观察相容，两种原抽取各自保留。后续还须用同一 f 核对胜负，单列分别有排列不构成共同支持。字母跨轮保留，既不入公开附着也不参与移交。

记 pᵤ=f⁻¹(u)。选 R10、R11、R8 分别加入 p_A、p_B、p_C，得基础背叛集 T₀。两 X 不同故至多两席。若 R5 生效且有带希望的关键人物含死卡，当前 T 为空，否则为 T₀。每次实际登记或提交都在常驻重算之后、开新声明之前查 [LL 专式](../math/forward/modules.md#ll) 的阶段锁胜。轮内首次锁胜者不改，完成已到的强制后续再直接终局。故后来正常实收一步可反排此前已经必锁且不容此步的组合，但不能把未发生的结算补作观测。

- 令 M 为已沟通卡集，D亡 为已死亡卡集。初值空。每个未拒绝并已合法登记的友好帧把发动卡并入 M，含⑤特许、妹妹及实际发动的内帧。每次实际死亡把实死卡并入 D亡。两者都是卡 ID 的集合，离场、复活、跨轮不减，重复不加，均不计实物。拒绝无登记、无标记，可重试。⑥查 p_B∈T 且 M 至少六张，⑨查 p_A∈T 且 D亡 至少五张。入口和阶段中都查，阈值在别的阶段达到不抢先锁。
- 未锁时，轮末合并所有失败因及主死。成功 W=H∖T，未终轮失败续轮，末轮失败在清盘前锁定 T，止于首次进入 C 推理或普通决战准备的边。只取该边实发内容，是否有 C 机会在候选内计算。普通资格的后发公告、C 的回答和普通答题均在域外。见[查询边界](joint-increment-boundaries.md)。

## 每行如何反证

[第四层清单](joint-pruning-checklist.md)中的父支固定本次发布、授权、K 与所在行假设。取任一该支的目标对，按可能对齐从同一路径取 f、制作、身份来源、真实日历、批前盘、次数和参数，实收仅限 K 的逐席列和选择组。表中直接条件由对应原边给出，接续条件由同一变量在其他边上的读取给出。因此若该组合无共同支持或投影矛盾，只有该取值的本次续行可排除。未到、条件假、任意未用、中断、其他来源和静默停点均另保留。停止理由仅限当前证据，其他行已有反馈仍须联立，不能将局部有支持计作命中。

L 表示活卡，N 为同区活卡，O 为同区其他活卡，依 [K4](../math/forward/cards.md) 核准查询原点。死亡用 [G3、G4](../math/forward/algebra.md) 将同批请求联立，经不死、护、从者替代得到实死才并标志及触发。军人另挡主死，不挡失败。主死公告遮住同因失败不撤内部登记。

## 主副线（12）

每个合法制作取一个 Y、两个有序不同 X。普通同名截顶保留来源，复制者和局外人不另占普通槽。所有“末败”只在已到轮末时检查。若只见失败，先取全部可致败原因的并。只有已排尽其余原因时才由结果反取该项。

**R9 的两个反向检查。** 若局外人合法取密钥，最终表已有该身份，不能再借 R9 增槽。若最终表无密钥，原规则又未自带杀手，则 R9 可以追加杀手，局外人也可取杀手，见[制作例外](joint-casting.md)。反之，R5 已自带杀手，R9 不得再追加杀手。[Q442](../../facts/data/faq/26eccf8c2674f8dd.json)的同名全报只用于核对模仿犯的公开结果，不能由题设制造第二个普通杀手槽。

|原键|条款与来源|制作增量|分支及直接限制|接续推导与停止理由|撤前提复核|正向与证明|
|---|---|---|---|---|---|---|
|LL.R1|<a id="R1"></a>叛逆的世界 [原文 3688324f10c26273](../../facts/data/rules/3688324f10c26273.json)|Y 关键人物①、因果残片①|本条关键人物、因果残片必有少女属性。末存在活关键人物 P≥2 则败|按属性筛本人和复制，再以揭示、末生死与密筛 I4。若前轮已实死，核其失败后本轮复原。符合者多则不定卡|模仿犯非少女不能复制该槽。I1 仅获能力不充数|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|LL.R2|<a id="R2"></a>封印的终末 [原文 22eecacc8074c2fe](../../facts/data/rules/22eecacc8074c2fe.json)|Y 因果残片①、不安定因子①|判版图密为实密加同区活卡实绝总数减实希总数，截零。⑨神社值≥2 可主死|当次位置与存活限制 E3、E11 及 I1 两种能力。反查实绝希的放置、移动和死亡，多个分解得同值则留|实物上限3不截此判定值。尸体不计，扣版图密不能扣角色实绝|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P) [T](joint-rule-pruning.md#T)|
|LL.R3|<a id="R3"></a>巨大定时炸弹Z [原文 71774563dbc655cd](../../facts/data/rules/71774563dbc655cd.json)|Y 主谋①、魔女①|末存在制作魔女初区对应版图密≥2 则败|需要此因就把魔女制作域与达标初区取交，再验制作占用。与 R2 同为 Y 不共选，读普通版图密，多解止|不随移动换初区。手下取本轮，远方无，未登场亦检|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P) [T](joint-rule-pruning.md#T)|
|LL.R4|<a id="R4"></a>恶魔的剧本 [原文 49231f667bc39e0b](../../facts/data/rules/49231f667bc39e0b.json)|Y 杀人狂①、监视者①|末本轮真实发生 E10 或 E2 则败。最终日⑨存在活监视者实枚≤1 可主死|据末因反查日历和通过者，另查⑨当前 I10 及枚数、军人。若此前已锁 A 不以末因改判，余因同观止|AI 效果不算发生。黑猫真发生算。标志和字母不入实枚|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|LL.R5|<a id="R5"></a>最终计划 [原文 303729c5923728b8](../../facts/data/rules/303729c5923728b8.json)|Y 关键人物①、杀手①、主谋①|实时查含尸的关键人物有实希望则 T 清空，条件失去即恢复，决战取锁定值|若有特殊锁胜反排当时已压制的支。若在相应阶段检查点达到阈值仍正常续行，查未选相应 X 或压制，再核希望及身份来源。二者同观止|不安定因子只借死时效果。关键人物死亡不自动清希望，已锁胜也不重开|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|LL.R6|<a id="R6"></a>SNS恐慌 [原文 fbd89382bc92fad4](../../facts/data/rules/fbd89382bc92fad4.json)|X 杀人狂①、网络名流①、传谣人①|附加效果空，三种槽均按表计|从同初区连带、⑤不安与⑨死亡反查 I11、I3、I8 的共同分配。R10 或 R4 同供 I8 时仍只一普通槽，来源袋保留|空栏不抹身份。多路不安同观不能断定本条|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|LL.R7|<a id="R7"></a>X异因子 [原文 1b09bb639e9c8994](../../facts/data/rules/1b09bb639e9c8994.json)|X 不安定因子①|⑤可给活 I1 的实际所在版图密+1，轮限一次|若版图实增仅有此源，则存在该地活 I1 且本轮未耗，再验是否跨学校或都市阈值以及 I2、I7 其他密源。多解止|不是持有者自身能力，领地不替实位。满版可静默耗，换轮重置|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [P](joint-rule-pruning.md#P)|
|LL.R8|<a id="R8"></a>我才是名侦探 [原文 a01eec4af41e8652](../../facts/data/rules/a01eec4af41e8652.json)|X 监视者①、密钥①、怪杰①|把 p_C 纳入 T₀，末轮失败且 p_C∈T 时有 C 入口|在实际收到可区分的入口消息时检候选资格和 R5，再联 f、X 与怪杰日历。若入口投影不分仍保留|抽到 C 不单证机会。未到入口不得预取资格、整组推理或答案|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [O](joint-rule-pruning.md#O) [T](joint-rule-pruning.md#T)|
|LL.R9|<a id="R9"></a>捏造的秘密 [原文 d1135a0bcf0976ca](../../facts/data/rules/d1135a0bcf0976ca.json)|X 传谣人①|有密钥则该身份获无视，妹妹不得制作成该身份。无密钥则追加杀手、主谋、因果残片之一，排自带项|以最终表检密钥有无，联动追加槽容量、揭示和⑥拒绝。若 R8、R10 或 R11 已选必有密钥，余下局外人选择仍验|局外人可提供密钥。追加不属自带，局外人也可与追加者同身份|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|LL.R10|<a id="R10"></a>真正的怪物 [原文 2b642eddb68b91ce](../../facts/data/rules/2b642eddb68b91ce.json)|X 杀人狂①、密钥①、怪杰①|加 p_A 入 T₀，⑨满足资格及五张已死亡锁 p_A|若锁胜已定位，按 f 反求席位并查此前实死边和压制史。⑨检查点已达五张仍能开新任意项则排当时的合取。只见单席胜还可为普通胜|复活再死不加。⑦达标须能到⑨。与 I4 同点先锁再清必然后续|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [O](joint-rule-pruning.md#O) [T](joint-rule-pruning.md#T)|
|LL.R11|<a id="R11"></a>神话收集者 [原文 557be7ad31dea2bb](../../facts/data/rules/557be7ad31dea2bb.json)|X 网络名流①、密钥①、怪杰①|加 p_B 入 T₀，⑥满足资格及六张已沟通锁 p_B|分别验入口、接受登记和后续提交。若本次登记即锁，则本次效果未开始。继续见效果可排登记即锁，仍留效果中解除压制而锁胜的对齐|拒绝不计，重复同卡不计。⑤够六须到⑥才验，已压制时可继续|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [O](joint-rule-pruning.md#O) [T](joint-rule-pruning.md#T)|
|LL.R12|<a id="R12"></a>超越世界线 [原文 fec5f0235307fb56](../../facts/data/rules/fec5f0235307fb56.json)|X 传谣人①|偶轮 J 得绝望，末轮 H 得希望，可同真|对应授牌缺失排本条，存在时并查 I5 和 E10 及前轮生死，再核手牌和授予时间。多源合一止|非末轮也可能有希望。首轮兼终轮可直接获希望|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P) [T](joint-rule-pruning.md#T)|

## 身份（12）

局内临时工原卡先覆平民，临时工？登场取原配且共享日历。每行印刷无视与 R9 的制作赋予先约束妹妹。实绝望附加必定，实希望最后清无视。[G7](../math/forward/flow.md) 中需 F 达门槛、首域可用且未耗，⑤特许仅有效无视医生①、上位存在①按各自条件。可拒才按普通无视二选、必定必拒，妹妹内调及明示不可拒另验。

|原键|条款与来源|普通上限、原特性|分支及直接限制|接续推导与停止理由|撤前提复核|正向与证明|
|---|---|---|---|---|---|---|
|LL.I1|<a id="I1"></a>不安定因子 [原文 42c8a4c346633100](../../facts/data/identities/42c8a4c346633100.json)|∞ 无视友好|学校判密≥2 获 I3 能力，都市判密≥2 获 I4 能力，可同真|四种阈值组合逐一验⑤可及和死亡前能力，再由 R2 或普通实密反查写入史。取得一项不能决定另一项|都市后来达标不追溯。身份未改，不因此触发 R5 或 I9 目标条件|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|LL.I2|<a id="I2"></a>主谋 [原文 a3bd0de93cbd862f](../../facts/data/identities/a3bd0de93cbd862f.json)|∞ 无视友好|⑤可为 N 一人或所在版图加密1|由实增反查持有者和视作原点，再验 R7、I7、实物转移及 R2 判定。若其他来源可达，不独占该次|领地或附 EX 活卡提供其他起点。满版可耗无差|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [P](joint-rule-pruning.md#P)|
|LL.I3|<a id="I3"></a>传谣人 [原文 3cb5a5b765c1c04e](../../facts/data/identities/3cb5a5b765c1c04e.json)|① ∅|⑤可为 N 一人不安+1|由目标反求起点，再查 I1 学校条件、I7 日期、医生及转移，联验⑦阈值。余源同观止|I1、I7 只借能力，不能把额外来源计成第二普通槽|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [E](joint-rule-pruning.md#E)|
|LL.I4|<a id="I4"></a>关键人物 [原文 793f5d6a1095422f](../../facts/data/identities/793f5d6a1095422f.json)|∞ ∅|实死强制败|已见同轮继续正常日程时排此前对应 I4 实死。查 I1 都市能力、死亡标志及 A 锁胜，再按 R5 看尸上希望。多因同报止|死亡请求可受替代。锁胜优先，主死可遮公告|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|LL.I5|<a id="I5"></a>因果残片 [原文 0686b8b237d57b47](../../facts/data/identities/0686b8b237d57b47.json)|∞ ∅|在场且前轮死则授 J 绝望，前轮活且 F≥2 则授 H 希望|反查前轮同卡实物和死亡，再合 R12、E10。公告只给并集，不能分出哪卡，未授则排全部已满足源|首轮无前轮。前轮活且 F<2 不授，本模组无平民转换|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [P](joint-rule-pruning.md#P) [T](joint-rule-pruning.md#T)|
|LL.I6|<a id="I6"></a>密钥 [原文 54b474de212701a2](../../facts/data/identities/54b474de212701a2.json)|∞ ∅|实死或友好走尽仍在场活时揭。每次公开本身份且轮号≤2，若有次日限 J 一张，并在 min(次日,末日) ⑨主死|由实收②整批仅一张反查同轮前日揭示，再查 I6、外部揭露、E8 与 R9。由同一任务查⑨军人或跳段，揭示可有多种原因|最后日揭示不跨轮限牌。第三轮后仍可揭。拒绝或被截断不补走尽触发|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [O](joint-rule-pruning.md#O) [P](joint-rule-pruning.md#P) [T](joint-rule-pruning.md#T)|
|LL.I7|<a id="I7"></a>怪杰 [原文 be338391056d1c33](../../facts/data/identities/be338391056d1c33.json)|① 必定无视友好、不死|制作须当事人。日号为三的倍数同时获 I3、I2、I8 能力|取公开日历容量筛制作，再以当天⑤密与不安、⑨单伴杀联合检源。能力独立编号，可由同一人产生，位置相同仍需联验|不因授权能力增普通槽。换到非倍数日不再授予，仍不死|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [E](joint-rule-pruning.md#E)|
|LL.I8|<a id="I8"></a>杀人狂 [原文 1d805adf8da6701d](../../facts/data/identities/1d805adf8da6701d.json)|① ∅|⑨强制若 O 恰一人则杀该人|先验 A 锁胜是否挡住这一步，再用冻结同区、护、替死及临时工强制合袋查实死，联到标志。死因未发止|R4、R6、R10 截顶仍可有复制或 I7 获授。两名同伴不触发|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A)|
|LL.I9|<a id="I9"></a>杀手 [原文 1d8571973f95a43f](../../facts/data/identities/1d8571973f95a43f.json)|∞ 无视友好|⑨可杀 N 中 P≥2 的关键人物。另自身 P≥4 可主死|分开检两能力的先后与余次，仅实际死亡者带 I4 能力才据此登记失败。先验 A 锁胜，中断不补未发项。主死还可来自密钥或 Y，未定源止|都市达标的 I1 不取得关键人物身份。军人仅挡主死|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|LL.I10|<a id="I10"></a>监视者 [原文 62fe348441f11142](../../facts/data/identities/62fe348441f11142.json)|① 不死|同区当事人有实绝望则强制其事件|未发生时若已证该轨活、无禁且有绝，排同区存在活 I10 的赋值，再查其 R4 或 R8 来源。达限本可发生则不能反定 I10|希望不能抹实绝望。手下禁仍优先，领地不扩张监视|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [E](joint-rule-pruning.md#E)|
|LL.I11|<a id="I11"></a>网络名流 [原文 d191f3ed7fd74790](../../facts/data/identities/d191f3ed7fd74790.json)|∞ ∅|死时同初区其他活人各不安+1。自身友好走尽仍活时给同集各友与不安+1，后项每卡轮限一|按本轮初区和提交后活人检整个向量，再算后续门槛及 I6、R11。若两名 I11，分别核各自限次。相同初区集仍可同观|已移动仍按初区。两次死亡触发不受友好后项的轮限|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|
|LL.I12|<a id="I12"></a>魔女 [原文 d5d201a2ef5ed4bd](../../facts/data/identities/d5d201a2ef5ed4bd.json)|∞ 必定无视友好|额外能力空，仍必定无视，制作身份供 R3|正常可拒却接受排当时仍有效的必定，再验魔女初区达标。只见拒绝不能定人，空栏无主动项可追|希望或不可拒例外可接受。核空依据见[原表对照](../math/coverage/audit.md)|[式](../math/forward/modules.md#ll) [C](joint-rule-pruning.md#C) [A](joint-rule-pruning.md#A) [T](joint-rule-pruning.md#T)|

## 事件（11）

[G8](../math/forward/flow.md) 的每个实际预定取同名同日事件。空日或中断跳过无判定。各轨须活且无手下禁止，I10 强制或分数达卡限度（仙人 X）即可通过。E5 优先 F，其余 AI 用实物总数，余用 U。零轨通过报未发生，非空报发生并登记一次。先分黑猫替空、教主重选两遍、双临时工按通过轨同批齐参，再逐段验仙人虚位、跟随与必然后续。仅真发生且完整效果的每次 χ 都为零，才追加无现象。清完已到强制后，无结束要求才正常至⑧。即使末段走尽也可能直接转轮末。⑥ AI 调用公开日历对应体，队长代 J 结算参数，指定其他席的选择仍属该席。无发生、首次、无现象或事件完成登记，按实际进度回外帧。

|原键|条款与来源|判定与执行|分支及直接限制|接续推导与停止理由|撤前提复核|正向与证明|
|---|---|---|---|---|---|---|
|LL.E1|<a id="E1"></a>不安扩散 [原文 066d291502fe0a89](../../facts/data/incidents/066d291502fe0a89.json)|通常|先选 L 一人不安+2，再给另一活人密+1|按先后差分筛有序异人，更新 I9 门槛与 R1 末判。不同轨可重合，同观参数仍留|若无第二人则跳过。教主每遍重新绑定|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|
|LL.E2|<a id="E2"></a>代行者 [原文 82705addb1961cda](../../facts/data/incidents/82705addb1961cda.json)|私下指派|J 选一席 i，再由 i 选活人死。各自仅收本人回执|授权席的选择组约束 i 与当时活人，再验实死、I6 及 R4。三席可辨跨席先后或同批，单席删零后可能仍同观|AI 代参时指派归队长。被选席的目标不自动公开，重做可改席|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [O](joint-rule-pruning.md#O)|
|LL.E3|<a id="E3"></a>医院事故 [原文 2eeebf69a95fdf59](../../facts/data/incidents/2eeebf69a95fdf59.json)|通常|医院判密≥1 请求院内活人死亡，≥2 另主死|由 R2 及实密、活人实绝希算档，验事件位置和 G3 防止，再验首次死亡、I6 及出口。多源同报止|R2 下零实密也可杀。军人保护不挡角色死，黑猫真发生可替空|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|LL.E4|<a id="E4"></a>失踪 [原文 ebfce947ae8ea94b](../../facts/data/incidents/ebfce947ae8ea94b.json)|通常|换位当事人至版图，再在实际所在版图加密1|每轨只直接移当事人，双工均非默认受护且从者①共轮限一，至多自动跟随。实移后用 R2 重算各地及 I1，受阻与原地同观止|无对应版图无实增，满版截顶。不能把实增归指定但未抵达的地点|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [P](joint-rule-pruning.md#P)|
|LL.E5|<a id="E5"></a>希望之光 [原文 36a3098eea9bb903](../../facts/data/incidents/36a3098eea9bb903.json)|友判|队长选 L 一人加希+1|用本人回执和实增反查目标，再查 R5、R2 和无视是否消失。未收目标私参时不借该列|AI 作真实当事人也读 F。仍须查 I10，不能由发生单推达限|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [O](joint-rule-pruning.md#O)|
|LL.E6|<a id="E6"></a>散播 [原文 9982335bf5a21113](../../facts/data/incidents/9982335bf5a21113.json)|通常|给 L 一人减实友2，再给另一活人友+2|同段同卡被选 k 次则扣 min(2k,实友)。首段零差只留实友零者，再以每轨第二目标排除该轨同人，联查 F 与 I5|希望不直接扣。首人无实友仍可选，无第二人则跳段|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|
|LL.E7|<a id="E7"></a>绝望之暗 [原文 155fe04a43af8288](../../facts/data/incidents/155fe04a43af8288.json)|通常|给 L 一人绝+1|更新实绝、P、U，再验 I10、R2 及 R9 无视。若未收后继，只更新相容路径|实希望可阻止必定无视，不抵销实绝的强制事件条件|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|
|LL.E8|<a id="E8"></a>自白 [原文 acadf1a7e80f6b0e](../../facts/data/incidents/acadf1a7e80f6b0e.json)|通常|揭当事人的卡与当前身份|从实收实名反查通过轨，联到制作、I6 到期及 R9。原工和衍生卡须还原到同一制作当事人|无 MZ 替名。AI 调用揭 AI，不据此改真实日历。仅揭示未必令 χ=1|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [O](joint-rule-pruning.md#O)|
|LL.E9|<a id="E9"></a>谋杀 [原文 52df9adba39bdfad](../../facts/data/incidents/52df9adba39bdfad.json)|通常|选 O 一人死|由实死和从者保护反查被选者、当事人同区及当前触发，再验 I4 与标志。替代来源未排尽止|不可选自己。空域跳过，护可消请求|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [A](joint-rule-pruning.md#A)|
|LL.E10|<a id="E10"></a>遗言 [原文 947e43d0580442a4](../../facts/data/incidents/947e43d0580442a4.json)|通常|当事人死与登记下轮希望同段|实死联标志、I6、I11，独立授牌联 R12、I5，真实发生另验 R4。不能从单张希望还原每个源|被替死仍可登记。无下轮无到期，调用不入 R4 发生史|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [T](joint-rule-pruning.md#T)|
|LL.E11|<a id="E11"></a>骤变 [原文 6ecf7f38c0991c79](../../facts/data/incidents/6ecf7f38c0991c79.json)|通常|初区版图判密≥2 主死，≤1 加实密2，无对应版图无此效果|以初区、R2 与军人筛两档，实增受上限3约束。教主下一遍重读，追至 I1 和后续日末，净值可同观|实密满也可因希望降低判密而无增。手下按本轮，从者按制作，不追现处|[式](../math/forward/modules.md#ll) [E](joint-rule-pruning.md#E) [P](joint-rule-pruning.md#P)|

## 交叉检验

1. **跨席顺序。** 取[代行者的两种真实来源](joint-increment-review.md)中均已通过且目标可合法同选的前提，教主两遍分别指派 0、1，得到 [(1,0,0),(0,1,0)]。换指派次序得反序，双临时工同段分别指派两席得 [(1,1,0)]。三席组串互异，任一已发布的错误首组都不能靠追加修补。仅 0 席时三者均投影为 [(1)]，若其余授权消息相同，则保留三种相容解释及所有相容参数。J [无权先看字母](../../facts/data/faq/35e27dce55ba9286.json)，不能要求其指派 p_A 或 p_C。
2. **标志及锁胜。** 已有五张已沟通，⑥未拒绝的第六张为上位存在，选关键人物加希望。若当时 p_B∈T，则先登记、并入第六张、锁 B，不能再加希望。把实希望放在更早已结清的关键人物上且 R5 已选，则 T 已清，此刻不锁，可继续。两支都已消耗本次，拒绝支才可按 G7 重试。另取未锁胜的一支，若在⑨取得第五个不同死者且有 A 资格，即使同批死者为关键人物也先锁 A。去掉当时资格便不能作该推断。
3. **位置与有效量。** R2 已选、医院实密0，唯一院内活卡有一绝无希望。通常事件判定与效果分开，若真实 E3 已进入非替空体，且事件视位等于实位、无防护、无不死，则医院读1，该卡必实死。加一实希改读0，实绝仍在。另取同区还有一名无希绝的活监视者的分支，该卡若为当事人仍满足 I10 强制条件，效果需按新活卡集重算。由此，见未发生要先验禁止与强制，见发生后无现象要另验判密、实死和替代，不能用一个“绝望已抵消”同时否定两条关系。

4. **解除压制的时点。** 取 R5、R11、R12，⑥已有五张不同沟通，唯一关键人物为尚未沟通、可发动①的[学者](../math/forward/cards.md)。给定其余条件均已满足，学者实友 2、实希 1，F=3。获准登记使沟通数为 6，此时 T 仍空。①清全部实物，沟通标志不消失，LL 无槽。此批后 T 恢复，依 [G4](../math/forward/algebra.md) 当即锁 B。故看见清零不能排 R11。若改成实友 3、无希，仍有 F=3，登记时即锁，清零不可能。另取模仿犯复制关键人物，令其持有一希至批后，则仍受压制，不能从六枚标志单推终局。
5. **代死后能否再发动。** 在 R5、R11、R12 下取⑨任意段，大小姐为无护关键人物且 P=2，与杀手和无护平民从者同实区，杀手自身 P=4，无军人保护。I9 第一项指定大小姐，从者代死，死亡标志归从者。没有 I4 失败，本例也无 R10，仍能以第二项致主死。撤去同区替死且大小姐无护，则她实死并失败，若第一项先执行便不再开第二项。仅有主死公告时仍要分别验另一顺序、密钥到期及其他合法来源。

6. **反查密钥的到期日。** 前两轮中，实际收到第 j 日②完整暗置仅一张且 j>1，则按 [G6](../math/forward/flow.md) 倒推同轮 j−1 日有密钥揭示，不能由第 j 日刚发生的揭示解释。再以同一来源检查第 j 日⑨。若已结清该强制批、无军人保护，必有主死。收到本日完整交替只证已到⑧，仍可能在⑨入口先锁 A。相反，末日第一次揭密钥也可能在当天⑨致主死，却不限制本日已经完成的②或下一轮②。第三轮起仍验揭名和亲自使用后的触发，但不立这两项任务。

### 第六张沟通标志的三条可达路径

复算第 4 项。取一轮四日，轮内禁商议，首队长 0，字母 ABC，R5、R11、R12。学者关键人物、职员杀手、刑警主谋、偶像网络名流、军人密钥、黑猫怪杰、大小姐传谣人。男学生、女学生、小女孩、教师、医生均为平民。仅第 4 日预定黑猫的医院事故，满足怪杰占日。R12 在首轮即授每席一张希望。轮初学者选实友。各日 J 只在三个不同版图放横、竖、禁友，没有幻想。除下列项目外任意项均不用，前两日正常交替。

- 第 1 日 0、1 各出友+2 给男、女学生，2 出友+1 给小女孩。⑥两学生各指定对方减不安，实扣零但已登记。小女孩①解除禁行，已沟通三张。
- 第 2 日 2 给教师友+2，0、1 分别给医生、学者友+1。此时教师实友二，尚不足①的三。⑥结束。三席各自唯一的友+2 都已用。
- 第 3 日 0、1 分别给教师、医生友+1，2 单出希望给学者。④后两者实友分别为三、二，学者二友一希。⑥教师①给男学生减不安，医生①给同院学者减不安，均减零，现有五张。接着学者①获准，登记后才清掉希望，B 在清零批锁胜。若 2 改用友+1，则学者三友无希，B 在登记边已锁，不能产生清零。
- 再取单出希望的路线，另加模仿犯复制学者，且第 2 日另预定男学生的 E5。男学生 F=2 达限，队长指定模仿犯获一希。第 3 日学者清零后，复制者仍带希望，T 仍空，不锁 B。这三份反馈各自检验对应前提，不主张它们此前全程同观。
