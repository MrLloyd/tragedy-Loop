# 统一程序的运行与独立验收

候选 `lake build algebra` 单独产出 `.lake/build/bin/algebra.exe`。构建目标显式导入 Round、Driver，未改原始程序。协议的原始查询和重放继续使用原始选择，新加 `effective`、`effectivePage` 仅作用于由规则包声明附加投影的时点。另见 [用户裁定](retry.md)。

### 原生隔离

在 lean 目录设置 `$env:PYTHONUTF8='1'`，运行 `python -B audit/algebra/paths.py`。输入只读旧隔离记录内的制作和非自动输入。每次将单个候选程序复制到本地新目录、清空 PATH，程序不读对照结果。外部先验证旧版完整日志与锁定值相同。比较模式相关标签、消息、轮、日、阶段、四席初见及投影和结局。用 `--record` 按二进制摘要保存实测。仅作为已有路径的回归对照。

- 第一批 [b131a697ea](paths-b131a697ea.json) 中 19 局有首差，含 HSA 轮初非法标签。对照 [dbec1ad484](paths-dbec1ad484.json) 修正了 HSA 的轮初申请和复原，均能结束。继而补齐触发、事件步骤尾、完成后和身份变化私信，[60185e0d9c](paths-60185e0d9c.json) 仅余两份地缚提前或延后一步。将日末前置和地缚选择合为原同一步后，[a9c18c826c](paths-a9c18c826c.json) 与 [756936077e](paths-756936077e.json) 的 21 局 2065 步均无首差。
- 加入可证明等价的历史权限索引。Calculus.Projection.readIndex_exact 对任意键证明 HashSet.contains 恰等于 grant.isSome，即便 schema 有同名键也按首个匹配结果。restrict_eq_projectAll 为函数外延等式，编译器仅以这个等式替换全历史逐行重扫权限。仍保留完整历史。在 FS 两日相同轨迹中，原首步到第 90 步约 9 秒，替换后约 1 秒。并发负载不同，仅作诊断。

### 独立复算

`python -B audit/algebra/independent.py` 封存原生程序给出的 19 份域、初见和日志后才加载 verification.reference。原始标签从旧测试输入表取，未将任何旧版盘面导入。检验每步模式、控制、讨论、组合与单射、选择和抽取域、角色、位置、实筹、牌区及落点证、EX、要求、轮日、字母、资格、问答、赢家、消息及四席投影。单步、重放及补步均核完整新状态。逐条变异首步队长、当局首个事件，要求报错位置精确到对应的边。

- [初次试跑](independent-fbfd36bb48.json) 中仅进入决战准备的十条路径错误地提前设置商议权限。改回制作的常规商议设置，答题及判定读取先前锁定资格。14:14:13 [第二次实测](independent-d1d3076954.json) 17 个主路径与两个对照、1824 步、38 项首差定位通过。此处尚未对照原结构的每个续帧、任务、历史追加记录和前轮快照，不能据此标 8.2 全通过。

### 逐项补证

- 14:15 重新运行 `lake build Rules.FinaleRound Rules.DealProof`、`lake env lean --run tests/FinaleRound.lean`、`lake env lean --run tests/Deal.lean`。实际装配 241 节点，191 地址。FS 商议、36 种首答、四席判定及逐题全部答对；LL 六种私密双射、逐席截回补放、重复字母拒绝。Q3 两来源同卡同地通过、异地冲突无跟随项。结合 [核验索引](space.md) 中的保重和来源计数定理，未引入专用求值函数。所有证明中新增业务公理仍为零。
- F7 通过 [Basis](../../Rules/Basis.lean) 将整数编码为一侧为零的自然数对。商余对正除数定义，负数用绝对值向上取整再取负，零除数输出空值。域外和显式零值不同。运行 `lake build Rules.Basis`、`lake env lean --run tests/Basis.lean` 验证 81 组有符号数、超机器字长、正负闭区间、空极值、集合与部分映射。其余 F1–2、F9 检查见[制作](casting.md)。

- 14:18:47 运行 `.\audit\algebra\space-weights.ps1`、`lake build Rules.FinaleCost`。实际图全部地址和自动出口的权重校验证明由内核重算，结果见 [FinaleCost](../../Rules/FinaleCost.lean) 的 all_destinations、all_costs、round_descent 和 reachable_descent。涵盖第 6 段、到期、内联完成以及动态出口，直接对任意成功自动边证明下降，无有效域筛选前提。14:21 重跑 `lake env lean --run tests/SpaceCostMachine.lean`，40 次真实再次声明共 123 步一致，隐藏自动环被拒。原始 WM 重试和逐席消息另见 [重试](retry.md)。后续改图须重新核对证书。


## 原始改选对照

在 lean 下执行 `lake build algebra algebraBranches`、`python -B audit/algebra/branches.py --record` 和 `python -B audit/algebra/branch_diff.py --record`。检查器 [AlgebraBranches](../../AlgebraBranches.lean) 直接引用统一机器，从 config 开始构造，原始选择串补步到终局。每个非自动点只改一次，排除原标签，放置按组合数与单射数之积取第 0、⌊n/2⌋、n−1 项去重，其他域全部展开。每条改选按原协议编解码一次，用 Space.Cost.expand 走到下一次交互或终局。按新增边检查字段覆盖、位置与死亡、身份与牌区、落点证、筹码与护卫、段号、胜者与续点、时间、来源及字母。包含原始主路径 2065 步。未递归展开改选，未声称对这些分支全部独立复算。

- [初跑](branches-b42967dc3c.json) 原输入 21 局，2842 次，7415 步。独立进程[首差分类](diff-d1d3076954.json)显示 169 次全为阶段 5 普通 J 能力的完成后处理从五步合成四步。根据 G4、G12 及旧帧展开规则，补充完成记录和后继，尸密存在余段时先检查中断，最后一段完成才登记。LL 早锁出口与字段共读当步资格。
- 14:34:44 [新检查器](branches-f2aeb593ff.json) 21 局 2065 步、改选 2842 次 7584 步；[两进程对照](diff-51c318decc.json) 的原域、放置三项和其余选项、各次新增步数、抵达阶段与最后一条边消息全部一致。此项对照不等于逐条业务证明。新图 243 节点、297 根，14:34:17 同版出口证书通过。


## 分页与同机成本

14:59:37 在 lean 下运行 `python -B audit/algebra/performance.py --record`，[记录](timing-5b2c41860e.json)包含二进制 SHA-256、文件大小、平台、每局补步、显式重放与峰值工作集和提交字节数。每个程序独立复制，逐局新进程，不计启动及初始化。含协议通信及解析，并行构建有负载，不视为纯算法计时。FS 置牌 40320 行，首后继七次中位数，分 2048 行逐页与全域严格比对且尾页外无项。

|程序|首后继 ms|首项峰值字节|全域 ms|分页 ms|全域后峰值字节|21 局补步 ms|21 局重放 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|原程序|0.658|33611776|480.642|581.824|75390976|907.00|488.00|
|表达机|6.449|35880960|505.537|1543.402|78790656|41694.88|24338.36|

新制作 LL 合法 17 人 17 日，不载入任何内部状态。医院事故中断首轮后在第 50 步进入整组推理。域为 17¹⁷＝827240261886336764177，程序没有展开全部答案。用独立十七进制分解在 0、1、正中、2⁶⁴+1、末二、末一、边界七处取页；页首与末项的 successors 与 step 完整状态相同。另提交全对答案第 51 步 C 胜，两程序均与各自显式重放的完整状态及四席历史相同。表达机峰值 41005056 字节，七页各 2.045–2.858 毫秒。数学证明见 Machine.page_exact、replay_add、replay_reach、reach_replay 与 Space.Cost.expand_exact、advance_only_auto。原字段名和内部载荷的无损投影待 7.5 同验，记录不隐去速度差距。


## 五对事件插入表调整后

15:49:59 重建 `lake build Rules.Installed Rules.FinaleCost algebra algebraSources` 成功。核验 installed_verify、starts、initial 仅用 propext 和 Quot.sound，placement_progress、progress_exact、reachable_descent 另用 Classical.choice。15:52:18 候选 33f7273cd4 的 [21 局](paths-33f7273cd4.json) 2065 步与 [19 路](independent-33f7273cd4.json) 独立复算通过。此处不代表旧协议全部状态字段等同或已完成全称证明。

