# 受信停点的初见与缓存核对

## 编码前的约束与推导

按[架构 02、05、09](../architecture/README.md)和[任务 3](../../openspec/changes/support-seat-decisions/tasks.md)，沿用[原入口证明](verified.md)、[规划权限](planning.md)和[后轮判据](later-guard.md)。ADR-002、006、007 保留正式正向层的制作、合法性、状态转移和发布，005、008、009 要求全局证据留在可信端。017 求解器及共享数学层不变。018、019 保护本人列与整步选择关系。[轮初可议](../../facts/text/articles/156717aa7f6b1574.txt)及[手下每轮由剧作家定区](../../facts/data/characters/b48749824ce70ed9.json)是规则。主人公规划只用公开信息是产品限制。

假定完整合法 JSON 制作、固定版引擎正确执行和解码、单局独占串行不重入、宿主认证并报告切席和真实外部输入。范围从首队长到每次最长自动尾后的实际停点，包括抽取、终局及按整段撤回的祖先。故障拒绝不在等价域。

1. 按 [CastingWire](../../lean/Rules/CastingWire.lean)、[九个附参](../../lean/Rules/CastingLayout.lean)及 [projectConfig 和 first](../../lean/Rules/Protocol.lean)，输入副本只对 extra 各键和 d 补空。state.config 与 J.secret 应逐值等于该投影，保留原 d 是否提供，LL 省写合法。初态固定字段与制作按线格式对照。m、talk、loops、days、d 和日历的日、标题、备注与公开初见相同。按 [F4](../../lean/Rules/History.lean)，同句柄单席 observeGrouped 的空前缀应等于该席 observe，覆盖三份目录。其余席公开部分逐字节相同，H.secret 均为空。核完才固定。上述值只作否决依据。
2. [Flow.start 03](../../lean/Rules/Flow.lean) 唯一发出初区消息，受众为单 J。过滤前核对此约束，无须根据区域内容推断任务。正确发布必通过，两次请求共同改错受众也须拒绝。
3. 由原逐边归纳，正常每帧投影、任务和域不变。缓存按槽和全值判同，命中值等于冷编码。仅当前已核帧成批写入，失败不发布部分桶，回看和否决冷算保持内部快照值相等。故旧可交付批次逐字节保留，反向交付仍须通过原任务、真域否决和同席当前票检查。推进、切席、撤回、关闭撤票，回看不授票。固定调用序列及核对恒定时，同公开值给出同 H 输入，同 J 授权值给出同 J 输入，匿名通知仍取本人字母。无新增策略、控制权或 J 窗口。个人只得原固定回执。

同进程请求共享求值定义。共同伪造目录、其他消息或真实控制可能仍自洽。不能证明来源、时序保密、全域不干扰或整组验收。

## 实现与实测

[入口](../../decision/visibility/verified.py)在 initialize 前独立保留输入副本，[会话](../../decision/visibility/__init__.py)只对该入口启用附加门槛。单席请求只取 0，无联合授权。私报在按受众追加之前检查。通过域与任务核对后浅复制桶表，复制本批涉及的列表，整批成功才替换。票据仍归原 PlanningSession。成功关闭不清除先前正确的编码，也不能撤回已经交付的字节。副本开销随已有桶数增长，未测峰值。

根目录 Python 3.12.10，沿用树内正式程序，开启断言。各项墙钟含本机同时运行其他验收的时间。

~~~powershell
python -B -X utf8 decision/audit/verified/faults.py
python -B -X utf8 decision/audit/verified/check.py
python -B -X utf8 decision/audit/verified_fix/check.py
.\openspec.cmd validate support-seat-decisions --strict
.\openspec.cmd validate isolate-forward-seats --strict
.\openspec.cmd validate fix-public-resolution-reports --strict
~~~

- [原故障](../../decision/audit/verified/faults.py)生命周期与 16 项关闭通过，22.48 秒。
- [原对照](../../decision/audit/verified/check.py)核程序摘要，九配置 31 路、628 次推进、3303 边，659 停点含重复前缀，640 选择、3 抽取、16 终局。四席授权 610、拒绝 2026，后轮开放 19 帧，17 对同观异控制均关闭。253.67 秒。冷会话共用任务解析，status 只验角色键。
- [新增验收](../../decision/audit/verified_fix/check.py)通过，34.32 秒。13 类开局故障含另一合法 talk 制作四列替换、类型混淆、目录和秘密错配。沿用旧 change 和 altered 变换，第二次推进同源错众在投影时拒绝。持续删首报的第 12 次推进在第 57 边读域后拒绝，未到 58。错误票触发末次 domain 中断，另测表决标签截尾。以上均监视批次和单项准备、比对原桶、检查无票无当前帧且进程退出。第二槽编码异常仅改暂存副本。正常路径核隐藏换角、切席、撤回重领、回看、跨局旧票、未证初区、57/58、LL 省写与抽取、97 边匿名独答、终局。三项 OpenSpec 校验通过。

## 旧证据为何不再全绿

保留[原复现脚本](../../decision/audit/verified_review/check.py)和[原报告](verified-review.md)。可用下列命令分别执行，避免首个失败遮住后项。最后四项在本版预期报错。

~~~powershell
foreach ($case in 'normal()', 'synthetic(False,False)', 'synthetic(True,False)', 'ordering()', 'boundaries()', 'synthetic(False,True)', 'synthetic(True,True)') {
    python -B -X utf8 -c "from decision.audit.verified_review import check as r; r.$case"
}
~~~

正常函数在新验收中通过。独立调用两个非共同损坏分支仍通过，低层缺少宿主保证的误放仍可复现，已有真实逐边回执的宿主拒绝。其余分支实测如下。

|旧检查|补强后的首差及后续断言|
|---|---|
|ordering 第 176 行|请求序列不变，prepare 次数由 3 变为 0，原等于 3 的断言失败。|
|boundaries 第 213 行|终局段通过。初见错配在构造时抛 ValueError，无法再读取 talk=1 的批次或取得首队长回执。|
|synthetic(False,True) 第 140 行|推进时抛 ValueError，读票、轮初回执、批次对象相同和三槽含初区均不可达。|
|synthetic(True,True) 第 133 行|仍按预期关闭，但原桶数加三的断言失败。其后三席各有错误后轮表决项的断言也失去前提。|

仅完成离线入口修复。仍须可信宿主维护当前性，未接入网络、策略和第 4 组，未更改正向、求解器、UI、提案或发布记录。
