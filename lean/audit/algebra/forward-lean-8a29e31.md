# 正向 Lean 独立只读复验 · 8a29e31

任务指定基线为 8a29e31。Git 因工作树所有权拒绝读取 HEAD，未修改配置，提交身份未独立确认。以下依据当前文件与[发布清单](release.json)核对。未发现当前正向入口错接或核心定理量词缩小。发现两处比较漏检和一处证据覆盖限制，均只记录，未改发布材料。无本地 .lake/build，依任务不构建、不运行严格验收。

## 发现与复现

1. **中，隔离验收不能证明工作区 forward 同版。** [verify.py](verify.py#L193) 193–199 将工作区 lakefile.toml 摘要覆盖成隔离版，再比较候选源。BIN[1:] 又跳过工作区 forward。若只有工作区 forward 的构建目标变化，这两项检查均无法辨别。隔离版自身仍受整表比较保护，普通模式会核工作区配置。已实测下列第一项内存变异通过，直接比较变异后的源码则报“拒绝切换 源码/lakefile.toml”。本次实际配置摘要一致。建议单列允许的配置差异，并在声称工作区可执行文件同版前比对该文件。
2. **低，缺键与空值混同。** [verify.py](verify.py#L134) 134–142 两层均用 get。下列第二项在声明表增添空值键仍通过。当前正常采集器要求记录结构和数量，不能据此删除现有非空定理。建议先核键集。两项均仅调用比较函数，未模拟完整构建。

在 lean 目录执行以下 PowerShell 命令可复现两次未抛错的比较。

~~~powershell
python -B -X utf8 -c "import audit.algebra.verify as v; d=v.data('release.json'); a=d['源码']; b=a|{'lakefile.toml':'changed'}; v.compare({'候选源':a},{'候选源':b|{'lakefile.toml':a['lakefile.toml']}}); v.compare(d,d|{'声明':d['声明']|{'unexpected':None}}); print('两次比较均接受')"
~~~

3. **中，九个定义根的空公理栏不能证明无公理。** [Evidence.lean](Evidence.lean#L32) 32–51 对定理调用 collectAxioms，对其余根直接填空数组。复核清单中 main、Round 三项、Driver 两项、Machine 两项及 Flow.beginGame 均为空。即使某个仅被 IO 入口引用的辅助声明依赖额外公理，单看该字段也不会报警。deps 只收类型和体直接使用且能定位模块的常量，过滤 Init、Std.、Lean. 前缀。它不表示传递闭包。源码摘要仍能检测锁定文件变化。建议单列定义根传递检查或标记未采集。此项为静态覆盖分析，未向 Lean 注入公理。

## 从运行实参反查数学对象

按 [arc42 第 02、05、09 节](../../../docs/architecture/README.md) 与 ADR-002、006、007、009、019，核对范围是正向模型、求值与协议。未改变共享定义、求解或决策层。

- [Lake](../../lakefile.toml#L3) 3–14、32–35 将 forward 和 algebra 指向 AlgebraMain。[main](../../AlgebraMain.lean#L3) 明传 program、extra、policy，次序与 [Driver](../../Rules/Driver.lean#L153) 153–160 的 serve → handle 一致，未用默认空策略。清单 1825–1837 的四个依赖吻合，实参顺序由源码核实，集合比较自身无法确认顺序。[Round](../../Rules/Round.lean#L12) 12、27–42 用同一 extra 装配，入口 6 加 reset，90 加 retireEffects，策略点为 200、219。
- Driver 81–110 用 p、extra 开局，有效菜单用 p、policy。[Installed](../../Rules/Installed.lean#L9) 9–11 把开局存在与解码且 Valid 双向关联。[Machine](../../Calculus/Machine.lean#L233) 233–242 的 Reach 从初态按任意成功原始步扩展。[ReachableInvariant](../../Rules/ReachableInvariant.lean#L33) 33–44 对所有此类前缀给 H、Inv，legal_prefix 以 parse 成功为前提。
- [审阅接口](Progress.lean#L7) 7–15 独立写出 raw。与 [Reachability](../../Rules/Reachability.lean#L10) 10–34 对照，任意 c、s 可达且未终局时分别存在原始、有效成功边。自动下降量化任意成功自动边，秩取 Finale.weights，证明甚至未使用可达前提。这里调用的是 Rule.reachable_progress。[内部同名引理](../../Rules/Progress.lean#L9) 9–29 要求 verify、开局、Reach、非终局，按控制点分解，all_modes 合并 Ready 和审阅进展。外层以 [installed_verify](../../Rules/Certified.lean#L50) 消去校验假设。旧 Proof.Progress 不在该证明链。
- [Policy](../../Calculus/Policy.lean#L26) 26–37 先验有效成员再走原始步。[EffectiveExact](../../Rules/EffectiveExact.lean#L65) 65–68 的全扫描限六友好，103–105 的双向式需要可达且规范化成功。[历史见证](../../Rules/FriendlyReviewHistory.lean#L140) 140–142 需要 Readable 与 Witness。[LocalEdge](../../Rules/ProgressTransit.lean#L80) 固定实际 program、policy。[Termination](../../Rules/Termination.lean#L9) 9–38、87–97 从任意原始可达起点排除无限有效路径，无有效后继等价于非空胜者。maximal_ends 要求有边就走，every_game_ends 另从 parse 成功构造初态。Driver 36–40、111–125 的 step 和翻页使用 normalize 后 dispatch，未强制有效筛选。任意原始选择序列终止不在结论内。
- [分页](../../Rules/DriverProof.lean#L12) 12–19 以规范化成功为前提对应整列切片及拼接。[重放](../../Rules/DriverReplay.lean#L27) 27–29、123–126 以 run 成功为前提，区分显式与自动补齐。[前缀](../../Rules/PrefixLaws.lean#L18) 18–30、54–68 覆盖日志重放、空日志起点合法切点、可达域与合法开局唯一性。[StateView](../../Rules/StateView.lean#L136) 136–137 只证明折叠拼接。
- [F4](../../../docs/math/foundation/state.md#选择分组) 115 起与 [协议](../../Rules/Protocol.lean#L119) 119–132 一致，逐整步先投影再计选择回执，删全零向量。两席各一次同批在三席列得到 [[1,1,0]]，分步得到 [[1,0,0],[0,1,0]]，单取首席均为 [[1]]。这是手算。[ReviewPrefix](ReviewPrefix.lean#L122) 122–169 另查拼接、缩席、切点。Driver 126–142 接收授权布尔值且另有完整状态接口，不能据此证明房间鉴权。
- 通用根另核 [Laws](../../Calculus/Laws.lean#L16) 16、48、56 的同域模式、终局无边、同输入成功结果唯一及 [exact_event](../../Space/SafetyExact.lean#L116) 的成功步日志追加。置换结论分别受 [冻结池](../../Space/Exchange.lean#L34) 34–37 的同戳同前态、[库存](../../Finite/StockBalance.lean#L88) 88 起的读取和排列、[转移](../../Finite/StockTransferLaw.lean#L57) 57 起的单移及其余普通请求、[同批](../../Finite/BatchOrder.lean#L59) 59–62 的完整索引排列限制。不能推出所有行动任意换序。

## 实际检查与未覆盖项

用 Python -B 在内存读取清单和源码。调用 verify.source、inputs、observations 逐表相等，分别 426、1998、15 项。最后一项核历史记录和摘要，未重跑对局。调用 negatives 的十项变异均被拒绝，包括删根、换类型、换体、占位、换依赖及五组异版。

独立提取 [CertifiedRules](../../CertifiedRules.lean#L1) 1–9 与 Evidence 3–11 的九项导入，逐层按行追踪 import，去重后含各自起点的项目模块为 410 和 76（分别从 CertifiedRules 和 AlgebraMain 出发，排除三个外部模块）。34 个定理根所列直接依赖模块均在证明闭包中，43 根所列项目模块均有锁定源码。逐名定位定理声明并区分同名空间。Evidence 20–34 的 34 定理、9 定义与清单声明键和类别相符。

对 [verify](verify.py#L66) 66–92 指定文件提取公理打印名，补全 ReviewPrefix、ReviewTransfer、ReviewFailure 的命名空间后与清单 2–243 的 50 键相等。29 个重叠定理的公理表相同，另五个仅由 Evidence 收集，分别为 maximal_ends、submit_perm、balance_perm、any_order、preserving。两表均未见 propext、Classical.choice、Quot.sound 以外的公理。扫描锁定 Lean 源的 axiom、sorry、sorryAx、admit、unsafe、implemented_by、native_decide、opaque，只有 [ProgressActs](../../Rules/ProgressActs.lean#L16) 16、27 和 [SafetyRules](../../Space/SafetyRules.lean#L119) 119、123 中绑定后被应用的局部变量 admit。

以上是源码交叉阅读、文本扫描及清单一致性实测。未重新导入 Lean 环境计算类型、声明体哈希或传递公理，未复验编译器、二进制、严格脚本子进程、全量规则翻译与运行时隐私。清单本身作为比对基准，未验证其外部真实性。
