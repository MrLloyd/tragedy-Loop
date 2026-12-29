# 受信离线输入核对

依[架构 02、05、09](../architecture/README.md)和[席位规格](../../openspec/changes/support-seat-decisions/specs/seat-decisions/spec.md)，限决策模块第 3 组。ADR-002、006、007 保留正式正向层的初始化、合法性和发布，ADR-005、008、009 下完整记录留在主持端，ADR-017 求解器无依赖。按 ADR-018、019 沿用[规划输入](planning.md)与[后轮判据](later-guard.md)。[基础规则](../../facts/text/articles/156717aa7f6b1574.txt)允许轮初商议，[手下](../../facts/data/characters/b48749824ce70ed9.json)每轮由 J 定区。主人公只用公开信息是产品限制。

## 等价与授权依据

域为受信同版、正确解码的完整合法开局及逐次提交一个正式外部标签后走完最长自动尾的停点，含抽取和终局。固定已认证席位、设置及串行调用顺序。初帧空日志。归纳假设已有逐项相同的完整前缀。[展开](../../lean/Space/CostExpand.lean)消费该标签并续走自动边至非自动点。从同一起点对返回列逐边 step，由正式单步确定性，逐项标签、消息、受众和后态与扩展日志后缀相等。反向，要求首项精确为提交项、余项全自动、末端非自动、全日志等于旧前缀接全部独立回执，故不能少边、添边或改变任何一次发布。撤回取归纳中已有的上一停点。此论证以真实初始化和正式执行正确为前提。

四列按同帧原始受众逐次对照，初见固定。核对通过时原投影收到相同有序值，公开 P、J 本人交错列、选择组与提交位置逐项不变。原任务、全值缓存及票据判据相同，故无故障时旧入口在该域能交付的每批仍能交付，反向每次交付必经原判据。其他席信息只能导致核对失败，不能补发任务。尤其手下私选两端仍关闭，J 初区无新增权限。故障路径不主张等价。

## 主持端调用

[VerifiedHost](../../decision/visibility/verified.py) 自行创建并独占 Engine。只在可信端运行，config 为完整制作，label 为当前正式域的单个外部选择或抽取，seat 由宿主认证。示例中的调用都在主持端，不能把对象交给策略或席位。

~~~python
from contextlib import closing
from decision.visibility.verified import VerifiedHost

with closing(VerifiedHost(config)) as host:
    ticket = host.select(seat)
    if ticket is not None:
        batch = host.inputs(ticket, seat)
        receipt = host.deliver(ticket, seat)
    host.advance(label)
    host.review()
    host.undo()
    fresh = host.select(seat)
~~~

只有 batch 送可信规划端，个人出口仅用 receipt。切席即使等待也要 select。每次选席刷新，取批和投递各自用原会话回查当前快照并比较，再检查原票。每次投影只读一次 state，比较完整 entry 的规范 JSON 字节后把同一 log 交原投影。四列 observe 逐列核对开局初见及日志实收。原任务与缓存看不到对照证据。独立 step 与 expand 共用正式进程，独立的是请求和逐边路径。菜单只作一致性否决。

推进和撤回先撤票。review 只复查上一外部停点，不改变当前授权，不发历史票。undo 弹出一个外部段且丢弃该分支，再核真实祖先。无祖先时两者均报错关闭。失去当前性或离开实况须立即 close，重新开局按真实输入重放。异常先清票再关闭进程，旧票、串局票和席位不符均不能取批。低层 [offline](later-impl.md) 仍依赖原宿主保证。

## 复算与限制

根目录执行以下命令，使用树内两程序和 Python 3.12。

~~~powershell
python -B -X utf8 decision/audit/verified/faults.py
python -B -X utf8 decision/audit/verified/check.py
~~~

[故障测试](../../decision/audit/verified/faults.py)用原基础011路径和同样的同步故障变换。首轮把初区私报改成全席并同步观察，投递前撤票。第 58 边两次选学校，删首报手下活行并同步观察，原本无票，拒绝新票。两处均要求未进入缓存。另测旧句柄、旧帧整体替换、自动内点、截尾、首项与回执损坏、单列、五种请求异常、回看异常及进程退出。16 项关闭及生命周期检查共 14.81 秒。切席、不同隐藏身份同号局、撤回同值重领、旧票、冷热字节与对象复用均通过。

[逐帧对照](../../decision/audit/verified/check.py)核对两程序摘要，复用[原审查](../../decision/audit/later_guard/check.py)的制作、外部标签、独立投影和预测。status 仅验收角色键。四个独立局并行，每局串行。九配置 31 条路径、628 次外部推进、3303 条边、659 个停点（640 选择、3 抽取、16 终局），含重复前缀。四席共授权 610 次、拒绝 2026 次，后轮开放 19 帧，17 对同观异控制均关。墙钟 202.99 秒，包括参考查询和验收，非单次延迟。每次复核读取全前缀和四列，每条新增边另一次 step。栈共享不可变回执字节，但每个停点保存前缀引用元组，长局引用总量可二次增长。

只测限定故障。信任正确版本、完整开局、真实标签来源、进程及串行不重入宿主。若同源连 step.entry 一致损坏，不能自证。不能认证席位、阻止宿主越过私有接口、撤回已读字节或保证调度和时序保密。没有网络、防篡改、通用认证、全域证明或第 3 组整体验收结论。未接入第 4 组。
