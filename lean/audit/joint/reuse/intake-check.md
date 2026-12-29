# 受理授权与追加席序核对

本项只核[正式输入](../../../Protagonist/Input.lean)中由 JSON 经 intake 到 Query 的授权来源，以及 extendsOld 成功时受众和有序席列保持。[证明](IntakeCheck.lean)直接展开实际定义。复用范围仍受[核签](../../../../docs/inverse/joint-reuse-signoff.md)及[架构第 02、05 节](../../../../docs/architecture/README.md)约束。

- 对任意请求，accepted 和 conflict 成功都给出该请求解码出的受众、实际授权位及 seatsFor 结果。缺字段时取原程序的 false。列数核验给出 zip 取左列无截断，逐项 mapM 只在成功时传递原席名，按下标回写组数不变更席序。因此查询目标的席序就是上述结果。outside 不返回可供调用的 Query。
- explicitJoint 对联合受众推出原始请求中布尔授权为真，顺序为 0、1、2。sameOwner 对任意成功扩展给出受众和席序相同。新请求仍须重新检查授权。仅凭相同席名不能沿用跨会话、跨程序版本、跨席切换的记忆。
- [实际协议](../../../Protagonist/Protocol.lean)在 open 和 append 的受理前另验联合列的显式席号，追加要求先查版本并对原计划及已记录目标核对扩展。more 按会话版本续算，不生成新受众。本项不证明房间的身份认证或授权人意愿，不替代跨请求表提交、历史一致性、前缀与调用链的验收。

在 lean 目录用 Lean 4.19.0 复查。四项传递公理仅涉及 propext 和 Quot.sound，explicitJoint 无公理依赖。

    lake -f protagonist.toml build Protagonist.Input
    lake -f protagonist.toml env lean audit/joint/reuse/IntakeCheck.lean
