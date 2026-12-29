# 单计划实际请求地址验收

在仓库根目录使用 PATH 中的 Lean 4.19.0、Lake 和 Python 3.12。

```powershell
python -B -X utf8 lean/audit/joint/reuse/address/check.py
```

[脚本](check.py)设置 LEAN_NUM_THREADS=2，只构建 Protocol 的 olean 依赖和[既有会话验收](../SessionCheck.lean)，保留在 lean/.lake。逐根输出[证明](Proof.lean)中的 #check 和 #print axioms，核对清单并限制公理为 propext、Classical.choice、Quot.sound 的子集。命名空间为 Joint.StepReuse.Traversal.Audit。

## 核验对象

按[架构](../../../../../docs/architecture/README.md)第 02、05、09 节及 ADR-017，验收单向引用唯一求解器。[原定义](../../../../../docs/inverse/solution-space.md)仍按同一原串、同一合法整步史、单席或明示三席的完整列和组串取证。这里只处理[后缀复审](../../../../../docs/inverse/joint-reuse-row-suffix-review.md)第 1.4 节的票地址，不改变正式正向规则、权限、投影、求解器或决策器。任意 Scope 的结构定理不签发许可。

- hintTickets 和 fullTickets 对任意旧 Trial、状态、写法、深度和根号成立。fresh 按最终长度减起始长度从 newest 头部取票。Unique 同时给出原票尾逐票不变、新票的 Address 映射 Nodup、每票同来源同绝对位置且路径以根路径开头。旧尾可含任意重复。promptGood 与 treesGood 允许非空父路径。
- [请求](../../../../Protagonist/StepReuse.lean)命中、未中都头插。single 直接分查找结果。join 拼接后段再前段，chain 对 bind 实际返回值及中间表应用续行。mapped 不增票，empty 处理 done。tickets 用 Calls 只取票尾等式，再消去共同旧尾。
- [遍历](../../../../Protagonist/StepTraversal.lean)中 fork 消去共同路径，逐字段还原首个帧。leftRows 在首中停止，否则递增原下标，帧为 edge(i,i,i)。rightRows 先算右尾，后算 follow(i,右尾长,i)，join 返回值仍按原槽左接右。siblings 用更大的原下标分离整棵兄弟子树，无须标签互异。正规化与行站点互异，执行槽 0 与递归槽 1 互异。余深归纳覆盖全等、失配、深零、正规化错误或无子、执行错误与成功下探。无请求分支不补票。
- [调度](../../../../Protagonist/Schedule.lean)由 rootedGood、dispatchGood 接入 visit，work 覆盖 priorItem、空页和三种 turn 页。oneGood 只在成功时推进。Progress 对每种来源给出单调计数和新票位置的左闭右开区间，prior 用 consumed，其余用 turn。transP 利用相邻区间不交。advanceGood、runGood、batchesGood 接到真实连续成功批，含零步和阻断。issued 从 Session.start 和安装有效 Grant 的空表出发，证明最终整列地址无重复、各地址小于对应计数且 consumed 加剩余队长等于初始旧项数。

## 边界

[分桶链](../bucket-chain/Bridge.lean)的反例保留，本文件 repeatAddress 对任意 Scope 复证同址同键两次可组成 Calls。失败后从同一断面重试、临查与正式计划同号都可复址。只要重跑同一个有请求的根，首张正规化地址就相同。不能把不同尝试合为一条提交链。

尚未给出从任意票反解完整原调用及其结果槽的可执行逆函数与双向定理。空页和零深根都可给出空票列，仅凭票无法区分。也未证明更换定位表后两次自适应遍历逐次票序和未中位相同，未重验协议全前缀授权、正向忠实性、编译产物或性能。见[后缀长链](../suffix-chain/README.md)和[授权核验](../GrantCheck.lean)。本次不签结 3.3、3.4 或启用。
