# 初始化表与制作族的协议核对

对 28d14c0 的[初始化接线](init-check.md)和[制作族接线](family-check.md)合并核查。按[冻结边界](../../../../docs/inverse/joint-reuse-signoff.md)保留正式原串、日志、历史重数、授权、版本及原始工作量。只在验收用的[投影证明](InitProtocol.lean)中清除 shared 与 table。

- [真实调度](../../../Protagonist/Schedule.lean)通过 one、workItem、visit 读取初始化表。one_eq 回到原 batch 的命中与错误，run_strip 清除表后回到逐项计费的原定义，run_forget 单独清除制作族值。strip_run_eq 对任意额度从 run_strip 两次改写得到。两条等式共同保证 more_eq，包括原会话在失败后保留的情况。
- 对任意输入行，先按[实际协议](../../../Protagonist/Protocol.lean)处理版本、授权、追加和受理。start_projection 给出清除两字段后的建计划结果，coverage 证明 Covered 的四项义务在清除前后等价。handle_eq 逐一分解真实分支，包括冲突、只记录、临时、正常与拒绝。不假定输入全都有效。
- request_eq 和 request_congr 对任意具有相同投影的旧会话给出回复和新会话的投影等式，含实际发出的压缩字符串。从无旧会话开始按请求列长度归纳，任何有限前缀均保持。此结论核对表值是否影响答案，不能证明展开次数、真实身份或操作系统传输。正常历史覆盖仍需 start_covered、append_covered 等的前提，冲突正确性另验。

在 lean 目录复核。六个根的传递公理只有 propext、Classical.choice、Quot.sound。只检查本分项，不授权启用。

    lake -f protagonist.toml build Protagonist.Protocol Protagonist.Projection
    lake -f protagonist.toml env lean audit/joint/reuse/InitProtocol.lean
