# 固定表生成恢复核验

按[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)及[关系证明第六节](../../../../docs/inverse/joint-reuse-relation-proof.md)，本轮只补[行内核验](row-check.md)列出的生成缺口。

## 实际接线

[Main](../../../Protagonist/Main.lean) → [serve](../../../Protagonist/Protocol.lean) → [Session.start、makePlan](../../../Protagonist/Schedule.lean) → [restrictSlots](../../../Protagonist/Propagation.lean)。gainsOf 仍取授权首列、FS、原名单及无友好声明条件。空列放行，有记录才由 inference 取 network 的完整结果交 propagate，沿用[队列](queue-check.md)及行内扫描。仅原 R3 配单 R6 的主谋槽受限。未改正向规则、授权、决策、界面、协议 work 或逐边验真。

## 断点与上界

networkStart 固定原域和表描述符。当前每次调用独立建层，内部层号为 0。fixed 持有全部坐标及读行函数，todo 首表持有未扫后缀。先枚举位置和同轮有序索引对，不预求行或判定同区。描述符准备本身一次完成。来源高位按人名出现位置、低位按同区和流言。配额四格依次为流言同区、双流言、同区流言、双同区。第二格拒绝。异轮及非递增索引不建配额表。

built 和 seen 分别逆存已完成表和当前已取行。cursor 取完成表数及 offset 除二的商余。已扫区间为零至 offset 左闭右开，拒绝记录按表号、偏移和原因逆存。其余已扫位置顺次对应已取行。未扫坐标全部保留为可能，原分支连轨迹不变。末格后另用一步结清，空表也结清。P 个人名位置、G 次记录、Q 个合格对的内部界为 G(2P+1)+5Q。此界计扫描步，不计准备时间或单步列表操作成本。

## 全称证明与实测

- advance_add 保持整个断点。progress 每步减一，complete 保证足额后无待办。invariant、saved 保持层、原分支、固定计划及已建列拼接剩余解释的结果。decode 和 networkFormula 只用于证明与验收。
- finish_eq、resume、generate、network_resume 证明按剩余界收尾等同连续执行。source_eq 对名单归纳，quota_eq 分守卫，network_eq 保持原域、原因、变量、行序及重数。inference_eq 和 restrictSlots_eq 对任意 Query 代入原式，保留原 network_scoped 与 inference_stable。
- Lean 4.19.0 构建 protagonist 成功。[QueueCheck](QueueCheck.lean) 22 条、[RowCheck](RowCheck.lean) 29 条、[BuildCheck](BuildCheck.lean) 35 条均通过。覆盖空输入、空表、重复位置、首末行、拒绝后恢复、跨表分段、超额、同轮和换轮。单独用 lean --stdin 导入编译模块复查 16 项传递公理，新增定理最多使用 propext 和 Quot.sound，原 inference_stable 另含 Classical.choice。

仅承诺同一次调用从 start 可达的断点，不能跨版本、权限或请求复用。未证明九配置接线、来源完备或真史满足 Models。甲同区而乙异区的两次同轮记录可让乙分别得到流言支持，固定乙后却不能同时满足配额。稳定不保证共同赋值。未作性能或发布验收。
