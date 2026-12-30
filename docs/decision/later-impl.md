# 后轮共同规划的离线入口

仅覆盖[席位决策第 3 组](../../openspec/changes/support-seat-decisions/tasks.md)。沿用[原命题](later-window.md)与[独立复核](later-window-review.md)的适用域。默认构造仍关闭整个后轮商议窗口。本轮没有修改规则、证明、求解、界面、房间或发布清单，没有生成行动。

## 主持端使用

在仓库根目录运行 `python -B -X utf8 decision/audit/later_impl/check.py` 可重放[真实调用](../../decision/audit/later_impl/check.py)。可信离线端持有本局已初始化的 [Engine](../../preview/native.py)，以正式首帧或外部输入经 expand 走完最长自动尾的返回句柄调用。示意如下。

```python
from decision.visibility.planning import PlanningSession

session = PlanningSession.offline(engine)  # 每局一次
frame = session.refresh(handle)
ticket = session.select(frame, seat)
batch = session.inputs(ticket, seat)
notice = session.deliver(ticket, seat)
```

主持端负责认证席位并串行使用。推进、撤回、切局或失去当前性时先 close，再以当时句柄 refresh。切席重新 select。refresh 先清票，回查或解析异常须停发，不能沿用上一次结果。review 只作受信回看，成功不切换当前帧，扩展入口回看异常也清票。即便恢复同值帧，旧票仍无效。Audit、句柄、票据、缓存及异常只留在主持端，不能把 Audit.notice 当投递接口。

获准时每个主人公可向可信规划端取三份按 0、1、2 排列的公开输入，个人出口仅返回轮初商议及三槽。J 无此通知，所有席位的 permits 均为假。没有代表权或提交标签。其他已支持的任务仍按[原规划约定](planning.md)处理，未增加代行或 J 初区。

## 为什么能开窗

[规则正文](../../facts/text/articles/156717aa7f6b1574.txt)允许轮初商议，[手下](../../facts/data/characters/b48749824ce70ed9.json)由剧作家每轮选区。策略限用公开信息来自[产品规格](../../openspec/changes/support-seat-decisions/specs/seat-decisions/spec.md)。按[架构第 02、05、09 节](../architecture/README.md)，正式正向层独占合法性、推进和发布。决策器只消费授权投影。ADR-005、008、009 的可信端核验与 ADR-018、019 的策略信息权限分开。未更改 ADR-002、006、007 下共享定义或实装，未接入 ADR-017。

1. [入口](../../decision/visibility/planning.py)绑定本局 Engine，核对固定 forward 摘要。[投影](../../decision/visibility/__init__.py)按完整日志的每项受众重建四列，与同一进程同一整步句柄的四次 observe 全列核对，核对初见公开分量及受众格式。私列仅供可信核对及原有本人路径，不能给公开任务提供证据。
2. P 只有无秘密初见和受众恰为四席的有序消息，保留重复、同时及撤下。[判据](../../decision/visibility/later.py)只读 P。按[盘差线格式](../../lean/Rules/History.lean)逐条解析盘面参数，独立分号令牌分行，检查键宽、等号、值和重复键。首轮阶段从商议到复原再到轮初，仅从这次轮初整报取证。首报角色必须活，手下必须在四版图之一，其他角色允许远方。首轮前没有旧位置，手下不延迟登场，故完整首报缺该键才能证无手下。后续合法撤下或未重报不改变首证。标题、备注、身份、决战复原均不取证。
3. 从第 1 轮按连续轮号与商议同报递推。仅对八种普通配置 d=1、后轮末公开阶段商议且首证无手下，才将待核任务变为既有轮初商议。两种 talk 均可。LL、d=0 无此次扩展。先确定任务和全值缓存输入，再核对真域为选、控制及讨论者均为三席、表决标签一致。真域只能否决。缓存按作用域分桶并比较完整值，不用私报、等待时间或控制决定通知。
4. 有手下时，一条 J 私选边两侧公开记录完全相同，实际分别等待 J 和三席。手下 57/58 两端均关。代行 40/44 和换派 44 同样不能定位。不能根据已选区或同区重选补发。

## 信任前提和最小反例

必须是同版正确解码、求值、合法初始化、从开局完整无损到当前的正式外部帧 S。包括抽取和终局，但不能在内部自动点调用。调用调度也不能泄露等待与私选。程序不认证宿主、当前句柄归属、进程来源、历史合法性或完整性。宿主无法保证时须关闭入口。摘要核对不证明编译链。未验证并发、网络、侧信道或任意被篡改的 Python 进程。

[删行复现](../../decision/audit/later_review/loss.py)只需从 FS 有手下局第一次复原删去「角色 手下 = 学校 活 ;」六个令牌，第二轮入口的整个 P 即等于无手下局，第二次同区未重报。仅日志丢行会被 observe 对照发现。若日志和所有观察同步损坏，语法和逐列比对仍可能通过，选区后的真域也会相同。此时没有公开判据能恢复来源完整性，不允许靠制作、布尔声明或新增公告补洞。

## 验收范围

[重放](../../decision/audit/later_impl/check.py)复用[独立复核夹具和对照折叠](../../decision/audit/later_review/check.py)，以 expand 逐外部输入推进。九配置 25 条路径、531 个停点，后轮开放 18 次，talk 两值各 9 次，第二、三、四轮依次 9、5、4 次。17 对同观异控制均关闭。含重复初区、临时工、转校生、神灵、模仿犯、空值、自由标题和备注。检查换角同值、切席、回看、恢复、冷缓存和强制同桶碰撞。[故障注入](../../decision/audit/later_impl/faults.py)覆盖结构损坏、单列偏差、整行丢失、域不符与回查中断。

样例不穷举制作、特殊登场、WM 槽、中断或全部合法历史。没有新增 Lean 全称证明。后续仍须独立复审实现、核实实际宿主的完整性和时序隔离，另审未证窗口。此处不签核第 3 组，不进入第 4 组。
