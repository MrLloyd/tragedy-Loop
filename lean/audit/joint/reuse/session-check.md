# 会话单步复用分项验收

限[核签](../../../../docs/inverse/joint-reuse-signoff.md)的 3.3、3.4 同计划正规化与执行。按[架构](../../../../docs/architecture/README.md)第 02、05、09 节和 ADR-002、006、007、009、017、019，九配置主人公单席或明示三席的每份原串与每条有限成功标签史仍按[原定义](../../../../docs/inverse/solution-space.md)逐列、逐组核对，包括初见、静默与重复。正向决定合法性，授权观察来自原协议。无主持数据、UI、决策器或验收代码进入求解。

## 调用与边界

[Main](../../../Protagonist/Main.lean) → [serve、request、handle](../../../Protagonist/Protocol.lean) → [run、advance、one、workItem](../../../Protagonist/Schedule.lean)。每项取一次带证结果和后表，成功时 accept 仍反转命中前置。page、batch、search、forest 保留为等式右端。表的 consumed 从零起，只有 A 出队才增一。

|来源|原串、入口及余深|地址|
|---|---|---|
|P|实际 initial 下标的压缩串，初始化后 hint，预算 0 层，首中短路|turn|
|F|layer 实际下标的压缩串，full 快速域，预算取实际 cap|turn|
|U|writing 的原串，full 原标签域，内层对角 page 为余深|turn|
|A|旧 Hit 原串、制作及完整状态，full 快速域，预算 0 层|consumed|

空下标不发票，坏串按初始化结果短路，仍整项计费。四路沿用[递归票序](traversal-check.md)与[单步全键](step-check.md)。检视 Lake 的 Schedule.c，one 只调一次 workItem，后者分支到 visit → dispatch → rooted 或 priorItem。rooted 各分支只取对应的 hint 或 full，priorItem 取 full。生成 C 的互斥引用计数分支各有调用点。StepTraversal.c 的 first、allRows 只对访问回调作 lean_apply_3，原搜索出现在未应用的规格闭包。ask 只取一次 request，StepReuse.c 的 original 只在未中时求值。Protocol.c 中正常新计划经 installGrant，more 经 versioned。此检查限本次 Lean 4.19.0 构建。

[单步类型](../../../Protagonist/StepReuse.lean)用 Scope 的布尔索引保留两类实参。Plan 即已验证范围，要求 seatsFor 等式。原有全称调度定理以及直接 Session.start 的测试允许任意 Query，内部范围强制 permission 为 false，不产生许可。两者使用[同一套遍历](../../../Protagonist/StepTraversal.lean)，Chain 不能跨验证标记。真实新计划先经过版本、席号、intake 和适用的扩展检查，再由 installGrant 读取实际受众、原授权位及有序席列，重建空表。授权不符报错。下方 accepted_install 验证此错误对已受理并成功建计划的请求不可达。单席缺字段沿用 false。冲突直接 blocked，无表推进。仅记录保留表。more 只读原计划。调用方在协议外手造的 Session 不具备身份保证。

每次新建都分配独立不可变表。版本号只在本地所有者和计划内编号，规则、表示和求值器固定在同一进程。没有按数字索引的全局表，故临查与随后追加即使同号也隔离。成功时原 commit 交付整个 Session，下一请求沿用原 Trial 的增量和票，无须再合并。失败及临查返回旧记忆。旧 saved 只供优先项，追加从新 U 覆盖。没有跨版本复用、表驱逐或票数上限，长会话内存成本待测。

## 证据

[SessionCheck](SessionCheck.lean) 的 work_link、one_link、advance_link、run_link、batches_link 跟踪真实后表。absolute 给出消费数加余长等于初始队长。real_chain 对任意键给出实际请求链及未中上界，起点已有为零。verified_chain 在装入许可后直接应用带授权的 once。只计连续成功链，撤销重试另算。projected 和原 one_strip、advance_strip、run_strip 同时清除初始化、票、表和编号后回到原逐项定义，含错误和完整答复。[InitProtocol](InitProtocol.lean) 验证实际请求投影与压缩答复。未改 [Fairness](../../../Protagonist/Fairness.lean) 的 Covered 或计费。batch_ok、advance_ok、advance_add、run_covered、history_union_iff、key_union_iff、[per_history、report_iff](../../../Protagonist/Projection.lean) 均通过，所查传递公理限 propext、Classical.choice、Quot.sound。

真实请求使用 spent、same，检查 P/F 跨批命中、合批重数、U 空串、A 连续编号、未授权、过期、只记录、临查、冲突与重开。另给 visit 合成可解析 U 票，构造第二项控制栈错误验证整批撤销，不主张这些构造可由真实游戏自然到达。实际 exe 按单席示例发 open、过期 more、两次合法 more，版本均为 1，状态依次 partial、invalid、partial、partial，结果数 1、0、0、0。

## 复验

在 lean 目录运行，任一失败即停。原生专项借用 continuationCases 链接响应文件，去掉首行测试主对象。仅在独立构建目录没有同名临时文件时运行。

```powershell
lake -f protagonist.toml build protagonist continuationCases Protagonist.Fairness Protagonist.Projection
.\.lake\build\bin\continuationCases.exe
lake -f protagonist.toml env lean audit/joint/reuse/TraversalCheck.lean
lake -f protagonist.toml env lean audit/joint/reuse/StepCheck.lean
lake -f protagonist.toml env lean audit/joint/reuse/InitProtocol.lean
$rsp=Get-Content .lake/build/bin/continuationCases.exe.rsp | Select-Object -Skip 1
$rsp | Set-Content -Encoding ascii .lake/session-test.rsp
foreach ($name in @('InitCheck','SessionCheck')) {
 lake -f protagonist.toml env lean -c ".lake/$name.c" "audit/joint/reuse/$name.lean"
 if ($LASTEXITCODE) {exit 1}
 leanc -O2 -o ".lake/$name.exe" ".lake/$name.c" '@.lake/session-test.rsp'
 if ($LASTEXITCODE) {exit 1}
 & ".\.lake\$name.exe"
 if ($LASTEXITCODE) {exit 1}
}
```

将[受理证明](IntakeCheck.lean)与本项在内存中合成，不向求解器导入验收模块。

```powershell
$OutputEncoding=[Text.UTF8Encoding]::new($false)
$inputProof=Get-Content audit/joint/reuse/IntakeCheck.lean -Encoding utf8 | Select-Object -Skip 1
$sessionProof=Get-Content audit/joint/reuse/SessionCheck.lean -Encoding utf8
@($sessionProof; $inputProof; @'
open Joint Lean Audit.SessionCheck
theorem accepted_install {q v prior s j}
    (accepted : intake j = .ok (.accepted q))
    (started : Session.start q v prior = .ok s) :
    ∃ g : s.plan.Grant, installGrant j s =
      .ok {s with table := {grant := some g}} ∧ Joint.permission j = .ok g.val := by
  apply install_ok
  rw [(start_query started).1]
  exact Audit.Intake.accepted accepted
#print axioms accepted_install
'@) | lake -f protagonist.toml env lean --stdin
```

仍依赖[既有前提](../../../../docs/inverse/joint-reuse-depth-check.md)中的初始化、可达性、枚举、观察与投影忠实性。未验证外部身份、资源上界、其他白名单操作的一次展开、独立复审或性能。不改发布清单，不启用。
