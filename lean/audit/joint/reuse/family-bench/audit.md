# 分项核查表

|核查点|观察和边界|
|---|---|
|来源|[原定义](../../../../../docs/inverse/solution-space.md)以同制作同路径、授权列和选择组为准。[F2](../../../../../docs/math/foundation/config.md)限定仙人在场才有自然数限度。只读来源约定，未重译规则。正式正向决定合法性，未改共享定义。|
|锁与构建|[lock.json](../lock.json) 448 项仅 Casting、Schedule 不同，当前摘要见环境记录。Lean 4.19.0，提交 6caaee842e94。[构建日志](build.log) 中目标为 [protagonist.toml](../../../../protagonist.toml) 的 protagonist 与 continuationCases。候选 8914b46fb51f4aad78a6c3a7e28c56cd45fb7a6d815dec026898559fe6e6185c 与作者相同。forward.exe、发布清单、启动器核对历史锁。正式启动检查拒绝此候选符合预期。|
|守卫|[Casting](../../../../Protagonist/Casting.lean) 的 delayed 在实际板上组合神灵和转校生。noHermit 遍历所有名单的 board 第一分量，精确匹配仙人。缺席时 extras 限度只有 none。assemble_zero 对任意槽谓词、收缩开关及层给出整族相等，故保留下标、空洞、重数和顺序。|
|计划|[Schedule](../../../../Protagonist/Schedule.lean) 的 start 在 makePlan 后绑定一次 family 0。生成的 Schedule.c 中两个互斥所有权分支各有一次零层和一次守卫调用。真分支存本计划带全层等式的值，假分支与 blocked 无条目。layer 零层读 initial，正层有证取值，否则照原 cap 构造。|
|定理|[Lean 实际输出](types.log) 中 page_eq 的提示读 initial，原串走 universal，结构按 a.page 并保留 q.budget a.cap。对所有 s，s.forget.page = s.page。对所有 s,n，s.forget.run n = (s.run n).map (fun (t,j) => (t.forget,j))。forget 仅清 shared。batch 先续 prior，accept 在 prior 空时才进 turn，错误沿 Except 保留。九项传递公理均为 propext、Classical.choice、Quot.sound。|
|协议|[Main](../../../../Protagonist/Main.lean) 到 [serve → request → handle](../../../../Protagonist/Protocol.lean) 再到 start 或 blocked、run → advance → one → batch → page。more 验版本，append 验完整扩展，重新建计划仅带 saved，临查丢弃试算，记录分支只改 recorded，错误保留旧会话。协议对应为源码检查，未证明序列化全称等价。|
|反例|[Continuation](../../Continuation.lean) 的仙人限度随 cap 改变，不能无条件共享。[复跑](continuation.log) 覆盖失效、同制作另一路径、静默、X=100003、256 地址。[FamilyCheck](../FamilyCheck.lean) 替空 initial 后 turn=4 地址 (1,0) 仍取原族，与深度 4m+17 的直接结果逐条比原串与路径。带一项 prior 时第六项才抵达。带仙人禁用、近似名与地点不误判、冲突无条目均[通过](check.log)。|
|未证|依赖正式正向合法性、可达求值成功、枚举与授权投影忠实。未冷建 Rules.Certified，完整公理由主调度另核。没有验证整组优化、内部物理复用次数或上线条件。验收脚本不供运行层调用，未改 UI、决策器、规则、求解器或发布链。|

在 lean 目录执行下列命令。专项复用 continuationCases 链接参数，去掉首行测试主对象。生成的临时文件只用于本项，结束后清理。

    lake -f protagonist.toml build protagonist continuationCases
    .\.lake\build\bin\continuationCases.exe
    $a = "audit/joint/reuse/family-bench"
    lake -f protagonist.toml env lean -c "$a/check.c" audit/joint/reuse/FamilyCheck.lean
    Get-Content .lake/build/bin/continuationCases.exe.rsp | Select-Object -Skip 1 | Set-Content -Encoding ascii "$a/check.rsp"
    leanc -O3 -o "$a/check.exe" "$a/check.c" "@$a/check.rsp"
    & "./$a/check.exe"
    Remove-Item -LiteralPath "$a/check.c","$a/check.rsp","$a/check.exe"
