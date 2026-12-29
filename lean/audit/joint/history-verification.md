# 第六步验收与启用决定

[实施任务](../../../openspec/changes/implement-joint-rule-pruning/tasks.md) · [具体表示证明](../../../docs/inverse/joint-history-search.md) · [编码前交叉审查](../../../docs/inverse/joint-history-review.md) · [源码独立复核](history-review.md) · [协议](../../Protagonist/README.md)

**第 7.2 项以[正式发布清单](release.json)和[启动复验](verification.md)为准。** 新版[正向正式验收](../algebra/official-931c8fd1c8.json)已覆盖此前的 24 处差异。按该版重新生成[隔离记录](clean.json)、[定理记录](proofs.json)与[开关对照](bench.json)。本页列出签发依据，末尾保留首次阻断的原因。

## 全称命题与调用点

[原定义](../../../docs/inverse/solution-space.md)对每一份合法原串和每一条有限原始标签列量化。以下按执行次序列明哪些由 Lean 检查，哪些依赖外层协议或人工审查。求解条件只读授权输入。复算用的真实制作和标签不进入请求。

|实际执行|依据与验收结论|
|---|---|
|[Main](../../Protagonist/Main.lean) → [serve、request、handle](../../Protagonist/Protocol.lean) → [intake](../../Protagonist/Input.lean)|逐行解析，先验字段、受众、授权、席序、组向量、观察范围、版本与扩展。处理冲突时不进入正常解集合。JSON 和 IO 边界按[独立倒查](history-review.md)与[真实请求](history_protocol.py)核对|
|公开初见、LL 字母|[Run](Run.lean) 的 whole_history_iff 包含三列初见相等，different_headers 排除异初见。LL 在首轮点 4 的六种排列中选一次，只有首盘已交才要求各席恰一次且互异。该前提由[正向调用复查](history-review.md)和 ABC、ACB、AAC 反例核对。没有将字母判断或解析器声称为 Lean 的端到端定理|
|[Session.start、page、batch](../../Protagonist/Schedule.lean)|正常受理时按九个正式模组的常量表建计划。首层 search 是取首命中的额外提示。结构格和已验证切点进入 forest true。通用格经 [writing_surj](../../Protagonist/Writing.lean) 逐份解码，深度随地址增长，进入 forest false。三者共用同一正式正向规则|
|[begin?](../../Protagonist/Search.lean) → [forest](../../Protagonist/History.lean) → [fits、exactView](../../Protagonist/Observation.lean)|[等价](../../Protagonist/Equivalence.lean)及[历史证明](../../Protagonist/HistoryProof.lean)连接初态、可达性、父停点、全部子树和静默尾。结构格的完整性另需 PlacementLaw。全域证明使用正常域全标签，无需结构提示完备。实际命中仍须逐步满足同一制作、同一路径、各席整列和组界|
|[传播](../../Protagonist/Propagation.lean)与[规则索引](rule-verification.md)|共式沿同一路径读写并回传全部相容后缀，矛盾仅截本支。有限域收缩用于白名单 FS 提示，propagate_iff 的共同赋值必须满足全部关系。每次严格删除才唤醒依赖项。[传播检查](PropagationCheck.lean)核对 37 变量逆传、有因与无因闭环、零变化、局部均有支持而整体互斥的三角。其他配置不套 FS 条件|
|[会话](../../Protagonist/Fairness.lean)|start_covered、append_covered、record_covered、pending_iff 和 run_covered 保证已验加未决恰好覆盖当前目标。每次追加从根重建搜索，优先重验实际旧切点。同目标也不继承旧键。advance_add 和 eventual_hit 给出连续工作覆盖。固定版本旧队列有 p 项时，再给至多 p+3(i+1) 项工作即可覆盖第 i 个通用格。单项终止以有限域和有限深度保证，不承诺现实时间上限|
|[逐历史及答复](../../Protagonist/Projection.lean)|restore_path 从完整日志还原标签，per_history 两向量化原串和原路径。key_union_iff 给出累计键像。report_iff 直接约束 Session.run 的 JSON 结果，逐批无重，只发新增键。Hit.wire 归空私人标题和秘密说明。[边界](../../Protagonist/Boundary.lean)仅补可见提示。临查丢弃计算后的会话，失败不提交|
|[启动器](../../Protagonist/run_protagonist.py)|只核验正式标记和实际程序摘要。[独立核对](history_gate.py)不写清单。缺清单、缺程序、程序异版、停用标记均拒绝，无正常输出。[正式检查](release.py)只按未替换的正向基准验收，写入前必须重跑正向严格检查及联合回归|

[定理记录](proofs.json)来自 [Theorems](Theorems.lean)、[CastingProof](CastingProof.lean) 和 [Run](Run.lean)，分别检查 49、7、15 处，去重后 66 个声明。传递公理仅用 propext、Quot.sound、Classical.choice 的子集。正式求解源扫描未发现占位、另加公理或不安全求值。程序只依赖实际使用的 103 个模块，隔离构建先完成求解器，再引入独立正向复算入口，见[隔离记录](clean.json)。本机、空目录与证明验收的联合入口 SHA-256 同为 `7c9b21691b716a263c303edc2a385ec54d1342b4703bc2440444b448fc95be28`。

## 本案 19 场景

按[本案规格](../../../openspec/changes/implement-joint-rule-pruning/specs/joint-history-search/spec.md)顺序核对。表中步号只用于离线截取原始路径。另见[边界输入与预期](history-boundaries.md)、[独立差分](history-cases.md)、[第五层 17 场景和第二轮 11 组](rule-verification.md)。

|场景|检查与结果|
|---|---|
|01 单席隔离|LL 的 ABC 与 ACB 对席 0 同观，各保留，合用三席才可区分。逐键核对导出不带他席私信、秘密文字和原始标签|
|02 联合授权不足|[协议](protocol.py)与 history_protocol 拒绝未授权、缺席号及逆序。原版本可继续|
|03 分组失真|缺组、零行、宽度与列和错误均拒绝。[ChoiceGroups](ChoiceGroups.lean)及[顺序复算](choice_order.py)另核 MZ 和 LL 的同时与顺序|
|04 同键第二条历史|第 90 步两种耗次、同一键，追加到 92 步先前已耗支空，后验另一支恢复原键|
|05 静默延伸|第 4 至 8 步五个停点全部保留。第 32 至 33 步八个停点含原点和不同来源|
|06 初见即查询|FS、LL 两种原串均含零步，实机三列空消息可查，不设字母前置条件|
|07 列前缀缺少共同切点|第 14 边从 9 到 11 条，10 条无共同停点，补齐与重开结果相同。MC 同边公告与槽差也按整步处理|
|08 临时查询|临查无键，版本为 null，后续正常续算和记录不变。[五行示例](history-example.jsonl)另核三席|
|09 选择分组变化|跨席补组、逆序和改为齐参均拒绝追加，可用 open 更正。各席单列投影不替代联合矩阵|
|10 跟随尚未结算|[MoveOrder](MoveOrder.lean)与规则 10 在 MZ 第 61 步核冻结位置，62 步才选跟随者。HSA 第 40 至 41 步另核|
|11 事件未发生|医生①减不安后两案均支持不发生。只验证判定，无事件效果结束要求，进⑧仅记录|
|12 提前中断|[边界重放](HistoryMeter.lean)核对轮末、商议、决战准备、C 推理、直接终局。MZ 双轨代死按中断出口，不补反馈|
|13 直接冲突|将医生案的自杀判定改成交付失踪未发生，两份制作在指定域均为零停点|
|14 共同见证不存在|患者案增不安与未发生各有解释，合取为零。男学生案可同时满足，保留|
|15 友好能力成功|两案增不安后 41 至 44 步各四个停点，不安变 2，均保留。46 步收到发生才排男学生案|
|16 替代原因|同一都市增密有 I1、R6 两路。移动后真实区域可令另一来源仍有效。未拒与拒绝重试的次数各自传递|
|17 暂无命中|单席第二次请求返回空 partial 且 complete=false，下一批可恢复。另验全域异头与 AAC 返回 contradiction|
|18 无限候选域|由逐历史定理及公平性证明。另以[续算](Continuation.lean)复核限度 100003、256 个对角地址、旧未决和分片 1+1、1+3 与整批一致|
|19 过期请求|追加后用旧版本 more 或 append 均为 invalid。继续正确版本，无旧键混入|

[逐行结果](history-cases.txt)按 9 配置 × 4 权限逐一比较两种展开，首盘范围内 426 个原始前缀、78 条匹配历史，历史及游戏键的双向差集均为空。核对起点和全部中间停点，无失败见证。另测 Unicode、零字符、同名公开文本与跨日增量。隔离进程复算全部 36 种首盘请求、第二天首次打开、补全和追加。另验 22 项格式与权限、6 项版本与改写、3 项越界以及故障原会话保持。

[849 项索引](rule-index.tsv)含 103 R、110 I、93 E、43 角色、21 牌和 479 FAQ。覆盖是对照每项来源、适用条件、当前正向装配、共式和保留依据。27 条合法重放、55 次查询中 54 次核对两种展开的整列停点。第 01 例 12 至 17 步的大分支只测提示展开。局部反事实检查与从根可达的重放分列，不能用有限数值代替全称证明。

## 同条件测量

[基线说明](history-baseline.md) · [变更前](history-before.json) · [变更后](history-after.json) · [进程计时](history_cost.py) · [单开关对照](bench.json)

Windows 10 x64、i5-10600KF、Lean 4.19.0。同一[三行输入](example.jsonl)，每行 work=1，键序列逐项相同，依次返回 1、0、1 个键。首项含进程启动。单次实测且有并行构建负载，只陈述本次观测。

|量|改动前|改动后|相对变化|
|---|---:|---:|---:|
|首次命中 ms|6106.62|914.34|−85.03%|
|追加空批 ms|896.79|371.02|−58.63%|
|续算恢复 ms|5388.85|2257.75|−58.10%|
|追加起至恢复 ms|6285.64|2628.77|−58.18%|
|峰值工作集字节|39,530,496|39,235,584|−0.75%|

same 和 spent 两个第 90 步续点按同一联合目标查至 92 步。原域独立计数 32 边。原首命中走 13 边。[计数器](HistoryMeter.lean)用摘要与基线一致的 Search、Observation、Stages、Cards 复查同一组有序标签，首命中访问 6 个冲突前缀，因冲突少走 1 边，另外 18 边由于首命中短路而未访问。现展开 30 边，比旧查询多 17 边，发现 15 个冲突前缀，实际避免 2 条后继，保留 1 条历史。必须继续核实命中后的兄弟和静默尾，不能把末层冲突数当成省下的边数。基线未直接记录冲突数，上述 6 和 1 为事后用原有首命中调用逐行复核所得。对照脚本的三席输入只增加显式 seat，去掉该字段后请求摘要与基线相同。另在 15 至 17 步核对放置检查从 49 边减至 2 边，两侧完整停点相同。

单开关对照的首槽候选 24→6、第二日可选声明 11→7、未发生的效果当事人 1→0、同轮追加 3276→1080。首槽自由、结束声明、事件发生、跨轮追加分别保持 24、1、1、76。这些是各自封闭样本中的操作数。持久会话可能重复保存同一路径，深层原串页和完整分支会增加时间及内存。

## 核验与发布边界

|启用条件|本轮签核|
|---|---|
|逐历史全称等价、分片和键差集|通过。正常受理域、任意原串、有限原始路径，独立于提示页完备性|
|每项前提适用|联合源码与当前规则定义已核。未将协议审查、字母时序及放置调用条件误计入无前提 Lean 定理|
|执行入口与实装一致|正式正向源码 426 项全部相符。联合入口与隔离构建和 66 项声明所核入口同摘要，实际依赖 103 个模块|
|独立推导与反例审查|通过。先修正同目标重发与全列初见，再校正商议尾项和效果边界。新正向正式发布后独立复核源码、定理与外层前提，未发现新增阻断项|
|回归及实际测量|正式隔离协议、故障恢复、八组对照均通过。按上述同一程序摘要保留改动前后计时数据|
|启用唯一入口|[发布程序](release.py)在写入前重跑正向严格校验、逐规则与阶段索引、协议、历史差分、启动和失配拒绝测试。任一失败均不签发。签发后以真实启动器复查单席与三席流程|

2026-12-29 正向发布清单 SHA-256 为 `1796547071e7607f9e202521c3912960ffa2a9ba179a3296a2f7310dbb1efb73`，正向程序 SHA-256 为 `931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe`。前次差异表中的每个源码摘要均与本版正式清单相符。联合检查直接使用本版清单。复核 [297 式、257 节点及七个字段闭包](stage-nodes.tsv)、[306 个模组条目](stage-modules.tsv)与[849 个原始来源](rule-index.tsv)。直接解释 Lean 定义和正式导出器重建的索引逐行相同。

### 首次阻断与解除

首次验收时，[正向差异表](history-dependency.json)记录了 24 个与当时正式清单不符的 Rules 文件。[Event](../../Rules/Event.lean)补导入已有的 Rules.Placement，解决 Round.closeMovement 未解析。旧正式程序摘要为 `002e9199d332ac867597a2b7f179421f6643e0550ddd21b930e6aa57ef9f3574`。当时的正向严格验收在 [check_graph](../algebra/bindings.py) 拒绝实装摘要变化，联合发布检查在 Rules/Cycle.lean 拒绝异版，入口按要求停用。

新版正向完成[独立复算](../algebra/recalc.md)与正式验收后，已核实正式导出摘要 `6c70fdb7bc5daa16782b75bc03ad169b3e6d6fd63c4e6ce007d5c9f31b18824f`，图与反向路径均与正向封存一致。前次候选记录仅保留作为过程证据。

## 本地复验

在仓库根目录使用 PowerShell、仓库 Lean 4.19.0 与 Python 3.12。下列命令保留测试台正在使用的正式正向文件。正式复验不使用候选选项。[快速检查](history_gate.py)默认核对摘要、计数和拒绝启动。加 `--replay` 会另建临时正向程序，重跑来源、传播、阶段、历史、协议、规则与单开关对照。独立重建完整联合程序用 [clean](clean.py)，耗时较长。

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ";" + $env:Path
$OutputEncoding = [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
Push-Location lean
try {
  lake -f protagonist.toml build protagonist jointBench historyCases historyMeter ruleCases choiceGroups moveOrder stageCases continuationCases
  if ($LASTEXITCODE -ne 0) { throw "构建失败" }
  python -B -X utf8 audit/joint/prove.py
  if ($LASTEXITCODE -ne 0) { throw "定理核对失败" }
  python -B -X utf8 audit/joint/clean.py
  if ($LASTEXITCODE -ne 0) { throw "隔离复核失败" }
  python -B -X utf8 audit/joint/history_gate.py --replay
  if ($LASTEXITCODE -ne 0) { throw "回归失败" }
  python -B -X utf8 audit/joint/release.py
  if ($LASTEXITCODE -ne 0) { throw "发布清单或启动检查失败" }
  python -B -X utf8 audit/joint/history_cost.py
  if ($LASTEXITCODE -ne 0) { throw "计时失败" }
} finally { Pop-Location }
python -B -X utf8 -m unittest discover -q
.\openspec.cmd validate --all --strict
```

只核正式状态用 `python -B -X utf8 lean/audit/joint/release.py`。该命令核对源码、程序和证据摘要，并复验启动器。签发新清单须先完成实际调用和独立审查，再按 clean、prove、bench 的顺序用各脚本的 `--record` 选项生成正式记录，最后运行 `release.py --record`。正向严格验收在 lean 目录执行并按正式配置构建。

构建默认目标仅 protagonist，唯一业务入口为 Protagonist.Main，其余可执行目标均在 audit.joint。生产入口不读取事实、测试夹具或真实主持数据。
