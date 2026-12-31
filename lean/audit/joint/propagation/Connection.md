# 第五层与第四层对接复核

本次只核数学证明、联合程序实现与第四层对接。生产入口的 SHA256 为 `84675bebd16eaedb06f61ebce86072b22e796f17d0844eb45c366ae738023b9c`。从 Main 递归可达 53 个 Protagonist 模块，外部业务依赖只到正式 Calculus、Space、Finite、Rules。136 个链接对象摘要见[原史复算](BoundedResults-8467.json)。发布清单未变，启动器仍按原摘要限制使用。

## 数学和实参

以[原始解空间](../../../../docs/inverse/solution-space.md)和[编码核签](../../../../docs/inverse/propagation-signoff.md)为准。增补见[复核路线](Route.md)、[第四层逐支等式](../../../../docs/inverse/joint-fourth-connection.md)和[组序核签](../../../../docs/inverse/joint-receipt-signoff.md)。本页补充[先前调用表](Calls.md)及[先前缺口](ReviewF4Current.md)，旧记录按各自版本解读。

1. 从 Main、serve 到 request 的纯函数边界见[入口检查](EntryTheorems.lean)。接受输入后，正常开局和追加的工作起点取自 accepted_start。对已经换版的 append，accepted_append 直接取出原请求额度、旧会话、真实 resume 与首批 run。未换版的拒收、临查与自动记录不满足该前提。冲突会话另按 intake 逐席初见一致和 LL 双射检查，不能对 reason 非空者套用正常版本的持续续算结论。
2. 许可之前，从全允原位通过 [InPlan.wire](../../../Protagonist/FourthOpening.lean) 同时取得五层受限片段和解码同值。当前计划按 plan_address，旧来源用 Issued.held、pending 和 previous_plan 取得前缀及许可。该步只保证同值存在，之后须在每个具体原位单独应用 all_origin。触发后的 FS 用 fs_given，其他配置从同一 Start、重放、授权全等及该原位 Decoded 构造 [Reading.tables](../../../Protagonist/FourthModule.lean)。其中 opening_true 和 fake_true 已从同一公告行取证，不再要求外给 Checked。
3. H/F 原位在 atPage 后、完整制作之前检查 [Receipt.keep](../../../Protagonist/Receipt.lean)。[整步](../../../Protagonist/ReceiptBatch.lean)从同一次正式发布取得盘差在前或在后。[整史](../../../Protagonist/ReceiptProof.lean)在每次成功步后延长同一非降函数，把每席按组重数展开的下标映到选择前盘面数。空组投影只推进盘面数。对所有 exactView 有 necessary。失败只暂缓，换版重算。[五个变体](ReceiptCases.md)和[原生输出](check-8467/ReceiptCases.json)涵盖错误合组、反序、等计数和外空洞。[制作](check-8467/CastCases.json)所测 11 个分支在四权限下各有 169 个保留、88 个排除、1 个外空洞，直接查 CastStage，和通过 Session 的组序测试分开计。
4. 对每个既有暂缓或未完旧页，Opening.old_page 从 resume_old 取回同页。无附加读值假设时，漏票必须给出解析失配及具体不同键。按[受限读值源码证明](ReviewJson.md)排除该支。Opening.recovered 对恢复列中每个指定下标单独交付，Opening.recovered_raw 直接使用原串。两者都通过 Opening.along 从首批之前拆工作量，首批已经消费和以后才消费均可。标准库 partial 压缩及解析的对应仍是指定版本源码证明，内核没有假定原树与重读树相等。
5. 任意可达父的每一未访原行，含负例，由 [row_arguments](../../../Protagonist/FourthArguments.lean) 从正规形和域成员取原步，无需先假设该行可执行或获选。FromStep 给出同一个标签、绑定环境、前置写、中盘、原消息、冻结更新、发布盘和正式输出。Action.raw 的回执、EffectSupport.published 的全列及 Interval.changes、link 的真实后盘均在这组实参上等值。EffectSupport.keep 恰对应本步 fits。完整模式 remaining 当且仅当可全等停步或仍有到层界的相容未终局前缀。后者的定量排除见[高度证明](../../../../docs/inverse/joint-height-signoff.md)，内核结论保留该析取。快速域只取子集，未访部分留待完整模式。停步与继续的双向式按 split_iff、Delivered、EntryCoverage.actual 接回同一原串，输出只在 additions 按键取首次，有限空批不判无解。

## 逐条反查的读法

[核对程序](CheckBindings.py)从原件和正向表达重建[实参路径](CheckBindings-8467.json)。每一行的键回到[绑定表](../../algebra/binding-index.tsv)和[独立见证](../../algebra/witness-index.tsv)同一行。分别读取实参或构造依据、段列行号、见证入口和范围。沿全部引用反查每个域内根，可区分初始化、初见、原节点和发布。受限的父节点输入还须按该条的配置、激活条件及实际参数限制 row_arguments。因其量化全部可达父和所有原行，这种限制保留同一输入和全部中间值。纯更新以 post.now 进入 t.now，后继从 t 取 snapshot，后续无读取时不能另造可观察结果。域外和辅助根不引入求解条件。

共复核 849 个来源，790 适用、32 部分、27 域外。2,477 项正向见证包括 869 静态核验、1,367 局部代入、135 合法历史、77 定理和 29 构造。487 个域内根为静态上界。每项见证的类型按原表保留。[同根复查](ReviewExpanded-e788.json)与[独立补测](IndependentScope.md)按实测另列。旧版 [414 组能力实参](ReviewBoundedUse.md)是九配置各 46 个号的局部代入。27 条实录有 26 次真实声明，涉及 8 个不同号。36 项同根的结束动作均未算作发动。换版只在 H/F 新增组序合取，原动作和发布因子对象摘要不变。

[五组旧入口有界复算](BoundedResults-e788.json)保留原始结果。新版从正式对象重做[九配置四权限与放置](BoundedResults-8467.json)，45 组与[有界参考](BoundedResults.json)同序同重。[新版医院原位](HospitalCases-8467.json)与[原版](HospitalCases-e788.json)仅对象清单和入口摘要不同。128 次对照在完整制作前完成，分别停用 301、311、312 和 317 后每处检出四种授权的差异。BTX 的两轮及耗护前提按[数学实例](../../../../docs/inverse/propagation-counter-btx.md)分别核对。

## 新入口的分项复验

|对象|实测与适用范围|
|---|---|
|行动与权限|[九配置原域及 21 牌](check-8467/ActionDeck.json)在放置时只限原主和联合视角，其余两席保留全域。[24 项行动](check-8467/ActionReplay.json)覆盖冻结跟随、拒绝后再试、AI 调用、零选择及相同列的组界交换。[权限负测](check-8467/ReviewAccess.json)另查同背异面、七种拒收和单席、联合开局。|
|跨时和恢复|[原串](check-8467/ReviewRaw.json)分别验证同头复用、不同初见和库存冲突。[调度](check-8467/ScheduleCases.json)覆盖追加、临查、自动记录、过期、重开、原位计费及 U。跨步传值按 row_arguments 与 link_of_execute，同史增量重算按当前授权实施。|
|FS、BTX、BTX+|[FS 14 组](check-8467/PlotReplay.json)核对同轮流言的共同主谋、跨轮复位、延迟登场及转移。[医院与覆盖](check-8467/ModuleReplay.json)在四权限下分别查发生、死亡批、主死遮蔽、轮末、第二轮、扣护与十周年指定对象。|
|MZ、MC、HSA、WM、AHR、LL|[分表](Modules.md)对应[30 条原始轨迹](check-8467/ModuleMatrix.json)，各停点查四权限及结构、半配、全配三档。分别核伪造与无现象、槽与银弹、地缚与群众、跨轮换 Y、移界后的爱丽丝、希望及清除后资格。[LL 实体域](check-8467/LetterEntities.json)另验 34 个合成盘的 68 个相反出口。|

[补充复验](silver-8467/ModuleMatrix.json)在同一入口重跑 30 盘，更新了[银弹断言](ModuleMatrix.lean)。第 38 步四种权限的完整列分别全等，双向保留另一当事人。第 39 步两盘均见发生公告，黑猫盘同时出现盘差，四种权限的完整列分别不同。黑猫盘排除小女孩，小女孩盘尚保留黑猫，至正文或出口可见再排除。先前矩阵未检查第 38 步，不据其断言这一结论。

## 本次交付边界

第五层数学证明、程序实现和第四层对接按上述条件核签。[实参核查](CheckBindings.py)、[对接复验](CheckConnection.py)和[行动复验](CheckActions.py)分别记录来源与执行证据。逐分句的最早可区分时点仍缺全量独立实触发证据，不能从共同根、局部代入或上述有界差分推出。中断的 e788 重查不计为通过。OpenSpec 5.1 及 5.3 至 5.6 保持未完成，未启用发布。

## 复编

在 lean 目录，使用项目指定的 Lean 4.19.0。以下命令输出到新的验收路径。历史文件不覆盖。

```powershell
$p = 'audit/joint/propagation'
lake -f protagonist.toml build protagonist
lake build algebraSources
python -B -X utf8 "$p/CheckBindings.py" bindings-new.json
python -B -X utf8 "$p/verify_proofs.py"
python -B -X utf8 "$p/BoundedRun.py"
python -B -X utf8 "$p/HospitalCases.py" --out "$p/hospital-new.json"
python -B -X utf8 "$p/CheckConnection.py" "$p/check-new"
lake -f protagonist.toml build Protagonist.PlotProof
python -B -X utf8 "$p/CheckActions.py" "$p/check-new"
```

[六组公理与源码摘要](proofs-8467.json)共 331 次检查，传递公理只含 propext、Classical.choice、Quot.sound。以命题类型为准，不能把源码层读值和高度界算作无条件内核结论。
