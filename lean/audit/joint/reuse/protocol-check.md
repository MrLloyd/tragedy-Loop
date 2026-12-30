# 制作族的协议投影核验

主调度在 572df81 的[会话层等式](family-check.md)上继续核对 [Main](../../../Protagonist/Main.lean) → [serve、request、handle](../../../Protagonist/Protocol.lean) → [Session.run](../../../Protagonist/Schedule.lean)。已核对 d6955f0、5d2a838、572df81、e7da4b7 的依次祖先关系。此分项不更改生产代码及受理范围。

[ProtocolCheck.lean](ProtocolCheck.lean) 使用真实协议定义。投影只清除 shared，不触及查询、授权、initial、游标、旧项、有序命中、记录、版本和原因。对任意初始查询、版本与旧项列，start_projection 将创建结果投影到 makePlan 的原式，保留建计划失败。对已建会话，coverage 双向保留 [Covered](../../../Protagonist/Fairness.lean) 的四项前提，不能倒推出所有任意构造的会话均满足这些前提。

handle_eq 逐项核对任意 JSON 的分支及错误。more 经版本检查和 run_forget 保持投影，追加与重开仅使用原有字段创建新计划。自动记录只更新 recorded，临查回到原会话，冲突与拒绝不能改变投影关系。request_eq 将结论延伸到所有输入行，包括解析错误。request_congr 对任意两个投影相同的旧会话给出实际压缩回复字符串相同，且下一会话投影仍相同。初始空会话相同，对请求列长度归纳，任意有限次删除旧共享值不改变任何回复。新建计划本次即使用共享值的情况另由 start_projection 与 run_forget 联合覆盖。

在 lean 目录运行以下命令复核。五个根的传递公理仅见 propext、Classical.choice、Quot.sound。此次使用 family-impl 对同一份求解器源码的已建依赖并以独立 Lean 进程检查验收文件。

    lake -f protagonist.toml build Protagonist.Protocol Protagonist.Projection
    lake -f protagonist.toml env lean audit/joint/reuse/ProtocolCheck.lean

这里证明删除制作族共享值不改变协议行为，没有证明所有协议字段的业务定义正确、操作系统与编译器实现、授权来源真实性或运行时资源充足。正向语义、原始解覆盖仍分别依赖[编码前核签](../../../../docs/inverse/joint-reuse-signoff.md)及逐历史定理的实际前提。更改其他缓存后须重验，不据此启用。
