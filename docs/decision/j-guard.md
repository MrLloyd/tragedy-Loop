# J 离线初区的撤票与回执

仅针对[独立复审的三个边界](j-private-review.md)，沿用[原判据及可信前提](j-window-review.md)。按[架构 02、05、09](../architecture/README.md)和 ADR-018、019，可信端只能否决，不得用当前控制或他席信息给策略补权限。修改限席位决策第 3 组离线实验。默认不开放私票，普通主人公观察、选择组和菜单均不变。没有修改正向、求解器或接入房间。

1. 一张私票的有效期必须止于本局下次选席，即使换席没有发出票。宿主入口会刷新当前快照，直接对同一 PlanningSession 执行 select 则可能保留快照。私票同时绑定选席标记和快照，任何低层选席先更换标记。只做回看不换标记。恢复或撤回到值相同的快照不能恢复原票。标记不进入策略输入、缓存键或个人回执。
2. [手下](../../facts/data/characters/b48749824ce70ed9.json)每轮由剧作家选区。[G5](../math/forward/flow.md)与[开局控制](../../lean/Rules/Flow.lean)规定首队长后 02 的有卡路径维持开局，下一点为手下初区。该自动边无原消息且不改可发布盘面，不能凭空产生选择。03 每次单 J 选一个区，恰好一份相应本人初区私报，没有选择组。首轮另有盘面阶段变化，所以不限制整条 03 只有一个消息。
3. 在显式实验中，按真实外部步的逐边记录先查上述必要条件，再接纳新停点。这样即使伪造的重复回执使本人判据为假也会拒绝该步。失败关闭宿主，不向任何席位输出诊断。真实授权仍只依据 J 自己的记录。此检查没有重算整个引擎，不能保证发现任意同源故障、认证或物理时序泄露。

## 主调度复算

在根目录开启 Python 断言并使用已核对的正式 forward.exe 及 status.exe。代码提交为 5f0a565、95d162b，[新增回归](../../decision/audit/j_fix/check.py) 为 a627569。以下五条在这一版本均退出 0。

~~~powershell
python -B -X utf8 decision/audit/j_fix/check.py
python -B -X utf8 decision/audit/j_private/check.py
python -B -X utf8 decision/audit/verified_fix/check.py
python -B -X utf8 decision/audit/j_cross/check.py
python -B -X utf8 decision/audit/verified/check.py
~~~

- 六种低层切席使旧私票失效。02 同源伪报和 03 重复私报均在接纳新停点前拒绝，未发布新私桶。另核九配置与三位首队长的 27 对自动内外同观、四区撤回、跨局、强制同桶和重领。
- 小样本 14 路 141 停点，17 次初区和 10 类故障通过。旧加固覆盖 13 项初见与状态故障、错众、截域、晚写、LL 和终局。
- 开启实验后[独立逐席重放](../../decision/audit/j_cross/check.py) 32 路 3,410 边、678 停点，J 初区 35 次含 21 次续轮，H 的 1,426 槽、J 的 98 槽与独立期望字节相同。默认关闭时[原始回归](../../decision/audit/verified/check.py) 31 路 3,303 边、659 停点，610 次授权、2,026 次拒绝。两组各 17 对同观异控均保持 H 关闭。
- [旧定向探针](../../decision/audit/j_cross/probes.py) 在 f4c1420 以复现旧行为为通过条件。该脚本中的 mixed、damaged 伪报和 duplicate 断言不适用于修复后的分支，原记录保留在该提交。新检查覆盖三个拒绝路径。

只完成离线核对，未签结第三组，未引入策略、网络或新发布入口。
