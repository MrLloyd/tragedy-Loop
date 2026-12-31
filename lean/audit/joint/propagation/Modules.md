# 制作补全前的模组限制与实证

适用[第 3 组核签](../../../../docs/inverse/propagation-signoff.md)约束下的[规则分表](../../../../docs/inverse/propagation-modules-rules.md)、[身份分表](../../../../docs/inverse/propagation-modules-roles.md)和[事件分表](../../../../docs/inverse/propagation-modules-events.md)。本文只记录 ModuleSupport 的实际参与项。F2 分配、FS、逐动作原值和逐边发布另验。下列读点均用正式 [Round.program](../../../Rules/Round.lean)，没有第二个求解器。

## 输入与投影

[Schedule.observations](../../../Protagonist/Schedule.lean) 从当前 Query 构造一次 [prepare](../../../Protagonist/ModulePanel.lean)。结构候选传入已加载的 Make.loadSlots 结果，再随 [CastStage](../../../Protagonist/CastStage.lean) 补全给定卡、日历和附参。每次调用 [Context.keep](../../../Protagonist/ModuleSupport.lean) 时，用该次传入的部分信息重建同一分支内的支持表。缺日历先依公开名和候选名单展开，MZ 总保留同名伪造项。未指定复制对象、BTX+ t 时分别枚举，固定后再取原面。未知保留可能值，缺加载结果时不据此拒绝。FS 交给 Plot，未见有效读点也不收缩。

[ModulePanel](../../../Protagonist/ModulePanel.lean) 只折叠已授权第一列的正规化公开盘差。每格保留批前及批后值，消息序位由该列计数。额外读入的 LL 字母逐席来自当前授权列。无其他席的选择、幕后消息、真实节点号、隐藏制作、未来盘或终局答案进入 prepare。共同日历用原日期为轴，跨轮读同一实例。真实事件段从“事件”至下一次阶段变化，单独记录出口。轮初、轮末用进入该阶段的盘差开段。AI 仅调用无真实公告。未见出口不把尚缺的轮末、死时或次日反馈当成否定证据。

[ModuleFaces](../../../Protagonist/ModuleFaces.lean) 依 [F2 复制和制作面](../../../Rules/CastingExpr.lean)、[G5 重装](../../../Rules/DealRestore.lean)与 [G2 当前身份](../../../Rules/DealLayout.lean) 拆分原槽、初面、复原面及当前面。临时工？读临时工原槽，复原后的临时工读平民。模仿犯共用复制对象的原槽坐标，十周年只覆 t 本身。角色轴以槽下标区分同名来源。一元、二元和同轴对角表以及存在来源选择器共用 [FactorJoin](../../../Protagonist/FactorJoin.lean)。先修订，再取全表共同支持。允许同名而来源不同的槽暂留，最终分配和次数容量仍由制作关系负责。重定向和已知实参变化均重建，无跨分支共享删值。

## 程序实际读点

|读点与正向定义|已接入的必要限制|延后或保留的分支|
|---|---|---|
|[6 复原授牌](../../../Rules/DealGive.lean) 与 [10–14、60 轮初](../../../Rules/Opening.lean)|[grantRows、startRows](../../../Protagonist/ModuleCycle.lean) 读本次复原活卡、前轮死者、旧友好、槽、终轮及奇偶。因果残片与叙述者按重装面检查。BTX 两版 R6、MC.R12、MZ.R1/R11、HSA.R3/R12 按前轮或初区取证。重复区附着需两类不同来源，全区总数不越过可用规则数。|遗言可能被黑猫替代，AI 可能调用，已见希望授牌时保留这些来源。学者可另加一不安。两个不同版图的隐蔽选项未按顺序恢复。|
|[20 放置](../../../Rules/DealPlace.lean)、[201 回应](../../../Rules/FriendlyDeclaration.lean)、[203–208 及 218 揭示](../../../Rules/FriendlyTail.lean)|[placementRows、identityRows](../../../Protagonist/ModuleIdentity.lean) 读 J 放置背数、狼人及预言家禁落，⑤独立或傀儡授权，拒绝的无视、希望优先及三卡禁止。明示身份检查当前面，活忍者可用制作表替名。虚尸按 HSA.R1 分流。同身份比较整组，公开 X 查候选 X，WM 奖励 X 查首项，当事人按日历轴绑定。|声明 X 不限定真实 X。可能妹妹内调时不强套 ⑤ 独立使用。回应重试的完整历史和全部友好能力号未在这里逆建。|
|[301 发生](../../../Rules/EventOccurrence.lean)|[actorRows](../../../Protagonist/ModuleEvents.lean) 依真键取事件名，以公告前盘检查生存、不安、绝望、希望、祭品、剧情加值、教主、AI、仙人附限、侦探选区、预言家阻止、监视者、强迫症和 AHR.E6。群众 E5/E6、E7、E9 门槛分别为 2、0、1，取当事版图尸数加实密。临时工两张分支取任一。|手下是否禁用和未定身份只用可能、必然界。未以一个身份的局部可能代替全部时点的实际共同选择。|
|[311 提交](../../../Rules/Event.lean)、[实际效果](../../../Rules/EventEffects.lean)|opening、heroSource、fakeRows 限定 MC 入口槽与银弹去向，黑猫替代，MZ.E3 伪造主死初区，MC.E6 封锁，HSA.E8/E9 与伪装自杀附着，自白对象，医院事故与恐袭的区域门槛。WM 有 [41–42 猎犬尾](../../../Rules/Passage.lean)，保留这一主死来源。|公告名不直接确定真效果。多段互调、虚位选项和教主重复轨没有全部独立逆建。只在实际可见的读点约束。|
|[G10 区域](../../../Rules/Death.lean)、[G3 冻结保护](../../../Rules/DeathBatch.lean)、[G4 死时](../../../Rules/DeathTrigger.lean)|areaRead、debitMatches、deathRows 按冻结活卡检查实际死亡与耗护。LL.R2 只加总实在区修正，整体截零。替死读取实位，忽略虚位。第 312 点死时失败先找本批死者中的支持，低都市密和无 WM.R10 时只余关键人物。主死同批遮蔽死时公告，缺失败不能据此删除。|已消耗护卫或已有死者的批次才启用分区扣护。未见任何盘差时保留不死、无目标和中断等可能。可能替死先保留，未恢复全部从者保护名单及转入总量。|
|[314–318 收尾](../../../Rules/Event.lean)|foolRows 在真实 MC 事件段内观测到实不安下降时要求当事愚者结清至零，可为已死者。|未见扣除不能据此否定愚者。无现象读完成及逐提交变化，单纯揭示不产生变化。未在本模块重建完整 difference 和剩余段索引。|
|[80、82、83 轮末](../../../Rules/Cycle.lean)|[endRows](../../../Protagonist/ModuleCycle.lean) 读出口、当前盘、此前失败和主死。已报失败且无主死时不重报。未出口时未收到揭示不排亡友。actualY 读本轮复原槽和 WM.R11 的另一主线。逐人来源与盘上固定来源取或。|看不到初区时不按肯定的炸弹结果排除。身份上界只约束已读槽。|
|[LL 锁胜](../../../Rules/Passage.lean) 与 [资格](../../../Rules/Finale.lean)|LLrows 只在 ⑥、⑨ 的终局消息和轮末分流处反推，A/B 按死亡、沟通标志与相应 X 检查，C 推理需 R8。R5 在清盘前对关键人物希望判定压制。席位顺序按已授权字母筛选。|[90–93](../../../Rules/Flow.lean) 只供审查继续正向验证。猜测正文、判定、复原和胜者不放进查询。|

## 分模组可复核证据

下列步号是审查端实际 log 长度，与节点 point 分列。四种授权分别是单席 0、1、2 和明确联合。比较同一份已收列上另一分支在下一读点前后的支持。替代的部分赋值只用于检查某项限制，不主张任意局部通过都能补全合法全局。

|配置|实际收缩与保留|
|---|---|
|BTX|[ModuleReplay.standard](ModuleReplay.lean) 第 39 步 301 后只余医生当事，R2 与医生平民仍可。41 步 311 后排 R2 和医生平民，留时间旅者。主死同时保留局外人关键人物、杀手、亲友。48 步静默 80 后仍留亲友，51 步 83 出口排亲友。第二轮 90 步 311 后仍留杀手，91 步 312 失败只留关键人物。100 步完整授权列全等。|
|BTX 保护|同文件 guarded 的两条三日合法路径在 127 步完成刑警授护，132 步 301 后同观，134 步 311 后，一条护减人活留平民，另一条护不减人活留时间旅者。|
|BTX+|anniversary 两轮 100 步，t 护士保留，t 医生破坏了医生的实际不死读面。|
|MZ|[ModuleMatrix](ModuleMatrix.lean) 用 isolated 6、7 的“自杀”公告，39 步尚兼容真自杀，41 步初区两密发主死，排真自杀，留伪造。|
|MC|8、9 的 41 步事故批后仍可无愚者，44 步已死医生清不安后排无愚者制作。银弹两条合法路径分别以小女孩、黑猫为当事，出现入口槽或阶段出口后排反向替代。|
|HSA|10、11 在 4 步保留调换职员与男学生的槽，10 步都市地缚后排除。区咒来源按制作面判定。|
|WM|12、13 在 38 步女学生声明时仍可交换女学生与男学生，39 步拒绝且槽升后排除不具无视的传谣人。|
|AHR|14、15 在 61 步仍可 R4 配 R7、R12，62 步 80 告知失败时，里世界奇槽不能单独产生该失败，另需死者爱丽丝。两轮在实盘和双面读取上复核。|
|LL|16、18 在 46 步可用 R10 代 R8，50 步进入 C 推理时排除。|

ModuleMatrix 另构建七条合法变体，全部由 Flow.beginGame 重新验证，仍走正式 Machine.step。

- MZ.E10 医生独处，连续杀人无人可选并收到无现象。MZ.E9 忍者自白只揭示，也收到无现象，此时排同名伪造。两局各 62 步。
- HSA.E5 分别以两密医院和空学校为当事区。33 步仍兼容两区，44 步一发生一未发生，各排另一版图，分别于 74 和 64 步终局。
- WM.R11 的情报商在名单，医生改持深潜者。首轮拒绝与死亡各升一槽，次轮复原槽为 2。实际 WM.R1 作为另一 Y 保留，改为 WM.R5 要另报失败，103 步终局实录排除。
- LL.R5 两局把关键人物和监视者在女学生与巫女间互换，希望落女学生。46 步均留两种制作，50 步分别入决战准备与 C 推理，各排另一种制作。审查端继续正向，第一局 90 清空实物后三席资格仍在，七题全答对三席同胜。第二局 93 正确推理，C 席 2 独胜。

## 定理、复算和边界

[ModuleProof](../../../Protagonist/ModuleProof.lean) 证明任意长度消息定位、段边界、授权全等时提取实读列及 keep 逐分支判据。[ModuleWitness](../../../Protagonist/ModuleWitness.lean) 的 simultaneous 给出全表共同函数赋值与实际联立成功的双向等价。sources_iff 与 some_source 要求同一来源下标确有一项满足，空候选不成立。[ModuleReadProof](../../../Protagonist/ModuleReadProof.lean) 与 ModuleProof 直接对 Rule.eval 证明 G10 条件请求袋、G3 主死保护与扣护公式，并给出普通单请求、覆面、群众、死后愚者、WM 追猎、奇偶和 C 资格等读点定理。

[ModuleBridge](../../../Protagonist/ModuleBridge.lean) 的 replay_reads 从合法初态、任意成功原始重放、非空授权列及 exactView 给出每个通知、各段首行、段内、出口的实际可达边、发布结果、同批位置与 EffectSupport.keep。前盘由此前授权消息折叠而成。[ModuleAddress](../../../Protagonist/ModuleAddress.lean) 的 split_read 把这条边切回原标签列的前后两段，replay_letters 对每个席位和字母给出出现在授权列且有真实发布边的双向判据。start_kept 与 before_read_kept 分别在原始起点和首个相关消息前直接给出所有非 FS 地址的 ObservationSupport，无需假设联立成功。

[ModuleSchedule](../../../Protagonist/ModuleSchedule.lean) 的 observation_iff 和 replay_iff 对接 Session.observations。Requirements 保持同一个原面、日期和来源赋值，same_day 证明跨轮同日期同公告只能使用同一个预定项。[ModuleSourceProof](../../../Protagonist/ModuleSourceProof.lean) 从该赋值取回死亡或耗护时的不死判定、已报失败的本段新死者来源、段闭合且无主死与失败时的完整负证、轮末亡友与揭示的双向关系、轮末固定来源或个人来源。上述取回定理只量化已给定的联合支持。

ModuleAddress 的 address_iff、reject_origin、keep_at_address 接入 [CastAddress](../../../Protagonist/CastAddress.lean)。Asked 的四档为结构名单、加局外人、加实际日期、带附参的各语义槽部分赋值。最后一档按 ObservationSupport 检查所有子集，覆盖实际路径前缀。非 FS 地址缺少这种支持必有已发布的相关消息，且至少一档中任一分支和任一共同赋值都不满足全部局部条件。keep_at_address 另外使用原地址解码、F2 和 F4 前提，出现相关消息时仍要求相应各档的共同见证。

[ModuleOpening](../../../Protagonist/ModuleOpening.lean) 的 decoded_extras 从 Decoded 本身恢复 copy 和 t 两个实参的生成域及 JSON 读取。actual_scope 证明四档均可取同一对实际参数，未知附参时也保留这个分支。[ModuleGrant](../../../Protagonist/ModuleGrant.lean) 的 keep_from_address 因而只需为该分支给出局部共同赋值。first_opening 在未出现通知、事件或轮末，轮初段尚无内行、出口、附着且制作无十周年覆面时直接给出 ObservationSupport，无需假设局部表成立。此结论要求解码种子和查询模组对齐。[公理检查](ModuleTheorems.lean) 的 77 项仅依赖 propext、Quot.sound、Classical.choice 的子集。

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ';' + $env:Path
Set-Location lean
lake -f protagonist.toml build Protagonist.ModuleGrant
lake -f protagonist.toml env lean audit/joint/propagation/ModuleTheorems.lean
lake -f protagonist.toml env lean --run audit/joint/propagation/ModuleReplay.lean
lake -f protagonist.toml env lean --run audit/joint/propagation/ModuleMatrix.lean
```

2026-12-30 在 Lean 4.19.0 实测。ModuleReplay 使用上述解释执行。ModuleMatrix 用独立空临时目录复制同版源码，在该目录构建同一审查文件的原生可执行，运行目录仍为 lean。可用上列解释命令复算，亦可带配置名、原序号、silver、mz-extra、hsa-extra、wm-extra 或 ll-extra 选择。审查端用 [isolated](../../isolated.json) 21 局和[银弹](../frontier/silver.json)两局作为基础组。基础组 306 个实停点，变体 64 个，合计 370 个。每个停点检查四授权三档，三档依次为结构和名单、半数槽与完整日历、全槽与日历附参。联合列另以正向 G5 生者和 Deal.current 对齐每张制作卡的实际读面，FS 在本模块只验透传。路径步界到达即报错。

联立等价的右端是给定表的共同赋值。keeps_observed 仍要求实际见证投影满足所有相关局部表。本文没有把每一条合法 Machine.replay 到这些前提的桥接逐项形式化，也没有覆盖所有 G7 声明、G8 段列、⑨ 联合来源和重试历史的制作前反推。相关逐边、全称完整性及发布门槛需要分开核对。样例与静态分表不足以证明这些义务。
