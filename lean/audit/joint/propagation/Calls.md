# 从真实请求到原史的双向对照

工作树入口以 [recheck](recheck.py) 复建结果为准。单席与明确联合使用相同模块。此记录区分程序已证明的性质和仍未消掉的前提。[主核签](../../../../docs/inverse/propagation-signoff.md)、[确定段补签](../../../../docs/inverse/joint-interval-signoff.md)与[首个多值域补签](../../../../docs/inverse/joint-choice-signoff.md)均为编码许可。

## 从外到内和从内回查

|调用及实参|向内施加的条件|反向可得的证据及界限|
|---|---|---|
|[启动器](../../../Protagonist/run_protagonist.py) → [Main](../../../Protagonist/Main.lean) → [serve](../../../Protagonist/Protocol.lean)|只允许核对清单和程序摘要后启动。每次读取一行，以上一 Memory 调 request，写 reply.compress 后刷新|[EntryTheorems](EntryTheorems.lean) 的 main 等式由 rfl 复验。IO、构建和 JSON 字符层另由隔离测例检验，不能从纯函数定理外推|
|request → handle → [intake](../../../Protagonist/Input.lean) → installGrant|对象布局、受众、明确授权、三席顺序、初见、组列同宽及非零、共同追加方向与版本|[ScheduleProtocol](../../../Protagonist/ScheduleProtocol.lean) 从实读输入分解成功变更。自动记录保留前沿，临查与拒收返回旧 Memory，错误沿 commit 回滚|
|[start、makePlan、panels、pickSlot](../../../Protagonist/Schedule.lean)|H 取普通提示页号，F 取同一对角位置的限度和页号，U 按二次对角给长度和深度。旧页保持其原计划与原地址，重核用当前授权及目标|[ScheduleRecovery](../../../Protagonist/ScheduleRecovery.lean) 逐票核对优先串、旧未完、已耗复核和普通时钟。不能把真执行、无值和有条件暂缓混为同一个进度|
|selectCandidate → [atPage、keep、path](../../../Protagonist/CastStage.lean) → [FirstSupport](../../../Protagonist/FirstSupport.lean)、[Plot](../../../Protagonist/PlotSupport.lean)、[ModuleSupport](../../../Protagonist/ModuleSupport.lean)|先查结构、容量与获配域，再查真实日期、原附参、当前语义槽、来源显省写法和逐卡条件。初见用本席的正式 F4 表达式。最后才读完整 JSON|[decode_address](../../../Protagonist/CastAddress.lean) 从原分支 get 反拆，日期、姓名、来源和附参同址。[support](../../../Protagonist/CastWireSupport.lean) 从同位解码及 F2 成功推出三个字段包含和正式复制成员。[selection](../../../Protagonist/CastSelection.lean) 还需 Reads。初见 initial_iff 和未触发 before_trigger 逐址成立。[FS 四档](../../../Protagonist/CastPlot.lean)从原附参证明有增密时只须一份完整同址分配及整条资源路径，反向亦然。触发后的真实历史到共同见证、压缩回读仍须全称核准|
|[visit、rootChoice](../../../Protagonist/Schedule.lean) → [screenedFetch](../../../Protagonist/Initialization.lean) → [RawSupport](../../../Protagonist/RawSupport.lean)|原串初次读取后查公开初见、正式解出槽表的精确容量和 F2。缺读、解析或解码失败按原诊断处理，未定不作冲突|[original、empty](../../../Protagonist/RawProof.lean) 从 Start 和真实初态恒定字段消掉额外前提。跨版 carry 以 extendsOld 的公开头与席序不变为条件，不继承依赖旧目标尾部的否定|
|[runPump、runBatch](../../../Protagonist/FrontierRun.lean) → [remaining](../../../Protagonist/Frontier.lean) → [Action](../../../Protagonist/Action.lean)|同一父及正规形，先扣真正访问的同模式原值。校验放置、原主号、组、回执，快速轮再按原牌关系取子域|rows_iff、original、[keep_execute](../../../Protagonist/ActionRaw.lean) 从原始成功步和同史相容推出保留。快速轮非穷尽。原始词与部分积仍需核实最早可收缩的分量|
|[当前效果](../../../Protagonist/EffectSupport.lean) → [连续段](../../../Protagonist/Interval.lean) → 造标签 → 正式逐边请求|当前成功步的发布投影与 fits 等价。先比每席规范列和完整选择组，再按控制、after、冻结与同一输入看后段。不从其它隐史借余量|[link_of_execute、back_necessary、supported](../../../Protagonist/IntervalProof.lean) 把同史成功尾投到连续段。anyChoice_of_execute 沿多处分歧逐下标检验同一行，建议失败仍回原域。[back_iff、complete_row](../../../Protagonist/IntervalComplete.lean) 反取真实成功全等尾或层末相容且可继续的真实前缀。仅凭当下 fits 不能证明后段相容|
|runEdges → 原始执行 → [Good](../../../Protagonist/FrontierProof.lean) → finish|原父上实际请求正规化或执行，保留父、子、结清位置、未访域及同观兄弟。命中必须 exactView|partition 按任一可达状态反分已达和未决，complete 按真尾长度归纳。同目标快速筛查用 fast_spent、Good.marked、reuse_empty 与 repeat_batch 检验，完整模式仍查未访标签。跨版不重复旧边，原位补访以 [Trace.once](../../../Protagonist/FrontierTrace.lean) 和实测交叉核对|
|[advance、run](../../../Protagonist/Schedule.lean) → additions → Hit.wire → request|保留逐写法、逐史的 saved，只在发布时对游戏键去重。正文只返回授权结果|[report_iff](../../../Protagonist/Projection.lean) 给出本批键差和每个候选有效性。[EntryCoverage](../../../Protagonist/EntryCoverage.lean) 从真实受理的任意行前缀给出 Live，固定正常版本以后，任一持续受理的正额度 more 序列上，actual 逐 w、逐 r 双向等价，same_history 连接追加与重开。依赖 U 公平性，不代替 H、F 的本位核验|

## 调度实际复核

[逐版脚本](ScheduleCases.lean)与[独审](Review.md)覆盖正常受理、续算、追加、自动保存、临查、换权重开、过期、错误及连续换版。原串缺字、解码失败、正式槽冲突、换头和同头复用见[独立用例](ReviewRaw.lean)。[实链 36 组](ScheduleTrace-interval.json)对照[确定段之前](ScheduleTrace-final.json)，首次打开以后为 132 次正规化、128 次正式执行、68 次在旧前缀上首次访问、412 次切点定位、172 次命中。未查出重复根或重复正式边。HSA 四个受众在首次追加各少 4 次正规化及 4 条边。此处没有把提前式求值计为正向进度，提前式的重复求值和时间成本要另报。

[独立污染](ReviewFault-interval.json)对停用、漏回唤、恒未知、只作后验、错删由 U 补回、丢静默兄弟、过期排除分别给出首个偏差。另有[跨步停用](IntervalCases.json)和同字节答复的调度污染。反例定位独立于键的最终并集。验收覆盖限定在明确列出的负测及实际读取，不能凭这些结果核签未触发的全部规则。

## 复编

```powershell
python -B -X utf8 lean/audit/joint/propagation/verify_proofs.py
```

[脚本](verify_proofs.py)从实际验收文件导入根构建，核对每个打印声明和公理名单，检查期间源码不变。[记录](theorems.json)按五组列出声明、传递依赖和参与检查的源码摘要。仅允许 propext、Classical.choice、Quot.sound。重复选取的定理仍按检查次数计，不能由数字推断命题足够。
