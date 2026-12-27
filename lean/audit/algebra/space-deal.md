# 放置与回收的可达证明

在 lean 目录使用版本锁定的 Lean 4.19.0 运行 `lake build Rules.DealSafetyReach` 和 `lake env lean --run tests/SpaceDeal.lean`。

## 量化和依赖

`Rule.Deal.Evidence.reachable_locations` 对每个由 `Flow.beginGame Round.program Round.extra` 成功构造的初态、每条 `Machine.Reach` 历史和每个实际控制地址建立 `ReadyAt`。它依赖 `verify Round.program = .ok ()` 这一静态程序检查等式，关联实装库时需由独立检查证明提供。没有要求玩家遵循特定策略或假设下一输入成功。

`reachable_placement` 在这条归纳上证明后手及三次主人公放置的 `Safety.Progress`。即存在非空的实际生成标签序列，其中每个标签都能前进，所有能前进的标签都在序列中。一般归纳使用 `Invariant.initial_full`、`Invariant.reachable_layout`、`Finale.round_flat` 和 `Space.Safety`。两项主结论的依赖仅为 Lean 的 `propext`、`Classical.choice` 与 `Quot.sound`。`node_checks` 无公理依赖。

## 证明链

- `DealSafetyRows` 到 `DealSafetyRecover` 将真实折叠、授牌、手牌、占位及回收表达与逐行语义关联。以不受限的具体牌实例建立各席下界，主人公保留同序号禁止密谋。
- `DealSafetyCollect`、`Pairs`、`Turn`、`Reveal`、`Fresh`、`Daily` 对每步建立原行和新行之间的关系。每次放置只消耗该席自己的手牌。序号与牌类共同区分实例。后手可用四个版图，先前已放置的主人公至多占两个，后续主人公至少仍有两个版图。合法选择由组合及无重复位置排列生成。
- `DealSafetyPlaying`、`Step`、`Installed`、`Order` 使用实装库中的表达和真实单步。任意队长导出的三席轮值依次各行动一次。放置时同时验证控制地址、输入模式、域、次序及后继。
- `DealSafetyGraph.node_checks` 对完整程序的所有节点及每个出口执行内核检查，区分复原、四次放置、翻开、回收、友好回手及不写牌区的步骤，检查对应阶段和写入位置。续点只允许落到不变量能承接的地址。复原使用每轮新的发牌结果，友好回手只能保留或送回手牌。翻开后不能再有暗置占位，回收后恢复各席下界。`DealSafetyReserve` 到 `DealSafetyReach` 最终以真实执行的提交结果证明归纳封闭。

## 实验

2026-12-26 14:57 的 `tests/SpaceDeal.lean` 从真实 FS 制作进入两天流程。每次后手选择竖向移动、不安+1、横向移动，主人公各用禁止密谋，均选序号 1。检查两次放置前及第二次回收后的各席手牌。8 次放置，共 75 步，按输入统一补步与逐步推进的状态和日志一致。

删去回收节点的牌区提交后，静态类型仍正确，`nodeOK` 拒绝。删去出口或将续点改为不存在的地址均使 `verifyNode` 失败。负例只构造局部变体，不修改实装程序。


## 首轮与当日入口的进展

在上述证明之后，增加 `lake build Rules.ProgressAddress Rules.ProgressFollow`。这些定理仍只读原始程序，检查使用同一 `verify` 等式。

- `Rules.ProgressReady` 以 `Space.SafetyDirect.checked_progress` 核验 114 个地址，包括首队长、手下初区、商议两分支、复原、轮初任意、日初、开始放置、翻开、方向、增加、减少、回收及各固定后继。真值守卫、互补守卫、单出口、互补出口、非空胜者出口及固定非空选择域都由对应结构证明支持。证书只列地址，原始表达变更后必须重新核验。
- `Rules.ProgressOpen.before` 验证轮前的三分支。手下先行与余下抽取、商议点互斥，余下二者由同一布尔判定覆盖。`draw_labels` 将真实 `LL.双射` 得值逐项还原，`letters_exact` 对照 3 个字母的无重复排列，`draw_progress` 证明字母节点域非空且每一抽取有后继。
- `Rules.ProgressCult.opening_progress` 验证轮初强制，学者与上轮死亡附身两维都拥有真实候选。没有需要指派的来源时由自动分支承接。`cult_progress` 验证每一项邪教能力都存在放弃选项，笛卡尔积种子为单行，逐项扩展仍非空，最后每项投影至真实标签。
- `Rules.ProgressMove.compatible_iff` 将 `G2.相容` 精确归约为每个来源键只有一个目的地。`Rules.ProgressFollow.reachable_follow` 在真实 `moves` 满足此条件时证明所有十处跟随提交非空。零候选时 `G2.跟随` 本身给出单项不跟随，一项时自动，多项时选择。各来源相容性另由上一步真实写入推导。
- `Rules.ProgressPack.classified` 根据完整图所有出口和真实日志前驱对每个可达地址分类。已证类只包含已有无条件可达进展证明的地址。其余分支保留独立证明义务。


## 同卡唯一去向与五强制非空

16:00:01 运行 `lake build Rules.Agree`。下列证明以实装公式、权限与出口作为输入。

- [结构传递](../../Rules/AgreeShape.lean) 验证 G12.J任意 每一项至多一个移动，[查表](../../Rules/AgreeAct.lean) 包括未命中默认项，[守卫](../../Rules/AgreeExit.lean) 由真实成功的 filterM、unique 与 transfer 推得。[方向](../../Rules/AgreeMotion.lean) 用累计量不出现引理证明相同卡实参得到相同去向。[入口](../../Rules/AgreeReach.lean) 用单步提交的实际写入值连接。
- [取行](../../Rules/AgreeKeep.lean) 覆盖自动第一行与手选标签过滤，[相容](../../Rules/AgreeCheck.lean) 从原相容求值为真推出每对移动同源同向，不要求预先给表行的类型。[事件](../../Rules/AgreeEvent.lean) 与 [五提交](../../Rules/AgreeForced.lean) 分别证明快照和环境更换后移动投影不变。consistent_round_moves 对实际 Reach 的三个提交入口成立。
- [乘积](../../Rules/AgreeProduct.lean) 从每列一个合适项构造相容整行，经真实 keep 保留。[移动投影](../../Rules/AgreeItem.lean)、[强制列](../../Rules/AgreeFactor.lean) 和 [全表](../../Rules/AgreeAll.lean) 对御神木、医生、鬼魂的非移动项取任一选项，胆小鬼取首项，空列按原公式处理。去掉先前组后同一张卡重复出现时仍有同一首项，故不依赖初始位置唯一。[table_total](../../Rules/Agree.lean) 对任意快照排除成功空表，求值成功由实装程序的类型安全另证。未加空选、保底边或次数上限。


## 实例与跨轮授牌

16:45:18 `lake build Rules.ZoneBack` 通过。ZoneBase 从 21 行实际发牌表达推出按持有人、模组与牌表生成的编号序列，核对牌组、份数、基础项不含授牌以及各席无重。ZoneStock 证明 stock 恰好保留旧的全部希望和绝望实例及原编号。除外保持、其余转库存。ZoneGrant 证明数量按持有人和授予牌种计，ZoneKit 证明各实例序号至多该计数，故加一不冲突。ZoneFirst 的 issue 在任意真实授牌条件求值分支上逐席产生相异且不越界的牌。ZoneCarry 和 ZoneBack 推出暗置、翻开、友好回手和回收的单项对应，authorized 由实装行回推 Invariant.cardKind。此处的发牌与单项定理仍待接入跨边归纳与留证约束。


## 实装放置与留证

17:14:02 重建通过。由 [ZoneDeck](../../Rules/ZoneDeck.lean) 的 reachable_ids 从实际制作归纳至任意原始可达状态。每个实例编号唯一，来源满足牌表、阵营、限额及模组，各区必有正确的空位或实落点。[ZoneLeader](../../Rules/ZoneLeader.lean) 核对实际首选、交替、三席轮值与不变量读取的偏移一致。没有改用默认队长来证明。

17:18:01 单文件 `lake env lean Rules/ZonePlay.lean` 通过。[ZoneChoice](../../Rules/ZoneChoice.lean) 由真实选择取得可用牌子列和合法落点单射，排除同阵营旧占位。[ZoneMatch](../../Rules/ZoneMatch.lean) 在逐牌折叠中保留两列的共同下标并推出同一新落点至多一张牌。[ZoneRecord](../../Rules/ZoneRecord.lean) 与 [ZonePlay](../../Rules/ZonePlay.lean) 验证留证调用用首张实例的实际持有人，查表后缀与选择时同源，追加的逐张合法落点完整保序。17:18:17 从标准输入把 kept_at 的结论替换成仅保留原记录，58 行按预期报实际含追加而要求相等，原件未改。下一步证明累计记录无重、同阵营全局互斥和回收清空。


## 全部原始历史中的实牌和预算

17:37:33 `lake build Rules.ZoneHand` 完成，267 个目标通过。17:41:05 起依次执行 `lake env lean audit/algebra/DealState.lean`、`lake env lean --run tests/SpaceDeal.lean` 和 `lake env lean --run tests/Deal.lean`。17:42:49 全部通过。第一份[独立检查](DealState.lean)同时核对实装静态检查已消去、所有合法首项、所有 Reach 历史、全部放置点，图检查无公理，动态证明只涉及 propext、Classical.choice 和 Quot.sound。后两份重验连续两日 8 次放置共 75 步、同号回手、删回收和删出口负例、九份制作、21 行去向以及方向等[逐项用例](deal.md)。

- [ZoneBook](../../Rules/ZoneBook.lean)、[ZoneSpread](../../Rules/ZoneSpread.lean) 同时保持逐实例记录和实牌的双向对应、每方落点唯一及记录无重复。[ZoneClear](../../Rules/ZoneClear.lean) 从实装回收条件排除残留明置，结合翻开后的无暗置性质推出全部撤牌。[ZoneGraph](../../Rules/ZoneGraph.lean) 检查提交和预写，覆盖复原；[ZoneTrace](../../Rules/ZoneTrace.lean) 从实际首项归纳到任意可达历史。
- [ZoneDeal](../../Rules/ZoneDeal.lean) 的 reachable_deal 对应 Invariant.DealState 全部分量。[ZoneHand](../../Rules/ZoneHand.lean) 的 reachable_reserves 把实际出牌席位、手牌去重、可回手下界和放置前的同方占位上界组合成 Invariant.Reserves。其余 H 分量和全局来源索引另核。

