# 协议可达会话的授权来源

对 3aecd34 的[实际协议](../../../Protagonist/Protocol.lean)和[接线](session-check.md)做独立核对。布尔索引允许在纯函数测试中直接构造未签发许可的内部范围。这里证明从唯一入口的空记忆开始，任意有限输入列都不会将这种范围交给下一批正常续算。

[GrantCheck](GrantCheck.lean) 直接导入 Protocol。Prefix 每次用实际 request 取下一记忆，输入行逆序仅作证明参数，不存入程序。Provenance 要求会话被阻断，或者能从历史找到一行，解析且受理成该会话的整个查询，表中许可非空并与该行解码的授权位相等。

1. 空记忆成立。旧记忆在拒绝、失败、临查时保留，已有证人仍在加长列里。只记录更新 recorded，未替换求解计划和许可。冲突进入 blocked，run 按 reason 直接答复，不访问搜索。
2. 新建成功时从实际 makePlan 取回原查询。安装许可成功后，证人即为当前原始请求行。grant_kept 按 workItem 所有分支证明 table.grant 保持，包括 prior。再按成功步归纳到 advance 和 run。more 必须通过 versioned，故只会续算旧计划。
3. handle_safe 逐分支核对实际 handle，再由 request_safe 覆盖解析失败和错误。every_prefix 归纳到任意输入列。runnable 对没有阻断原因的会话排除空许可。joint 进一步推出历史中存在实际受理该查询、显式授权为真的输入行，目标席列严格为 0、1、2。

[受理证明](intake-check.md)另核 seatsFor。这里没有证明外部身份、授权意愿、网络传输或调用方人为构造的 Session，也没有根据某一行曾经被授权就跨会话复用表。该命题只覆盖当前版本同一进程的实际协议状态。正式答案和逐历史覆盖另见[协议投影](init-protocol.md)及[调用检查](session-check.md)。不据此启用。

在 lean 目录复验，七个根的传递公理仅含 propext、Classical.choice 和 Quot.sound。

    lake -f protagonist.toml build Protagonist.Protocol
    lake -f protagonist.toml env lean audit/joint/reuse/GrantCheck.lean
