# 固定上界队列分项核验

依据[冻结方案](../../../../docs/inverse/joint-reuse-fixed.md)、[关系证明第六节](../../../../docs/inverse/joint-reuse-relation-proof.md)与[核签](../../../../docs/inverse/joint-reuse-signoff.md)。仅涉及 ADR-017 求解器内已建完的有限上界表。

## 实际入口与恢复

[Main](../../../Protagonist/Main.lean) 调用 [Protocol](../../../Protagonist/Protocol.lean) 的 serve。新计划沿 [Schedule](../../../Protagonist/Schedule.lean) 的 Session.start、makePlan 取 [Support.restrictSlots](../../../Protagonist/Propagation.lean)。无 gains 时放行，否则 inference 对 network 的来源表和同轮配额表调用 propagate。FS 守卫、授权输入、制作槽与正式验真未改。表内无异常通道，没有新增错误转换或跳过任何搜索调用。

propagate 以全部表为初队。pump 每次读旧域，完成一次 revise 后才交付 Pending。未变化只去队首，严格删除按删除变量过滤整个原表序，每个相关位置本次只追加一次，包括自身，不合并不同位置或先前待办。倒排按需过滤，未预建索引。resume 必须传同一 rs，队首为下一位置，零额度原样返回。当前调用一次给足燃料，不改变协议 work。状态没有绑定目标或版本，不能跨层使用。没有建表或行内暂停，整表耗时无法由此切分。

## Lean 核对

- pump_projection 对任意满足原零步、空队、递推三式的分支函数证明投影相等，含顺序、重数及完整轨迹。pump_add 保持整个 Pending。
- pump_empty 使用余队长加域长乘表数作为上界。每次严格缩短至少释放一轮，新增至多一轮。propagate_complete 证明任意两段合计原预算 (N+1)M 时余队为空且分支等于实际 propagate。N 取列表长度，允许重复。
- pump_safe 对任意暂停点要求队内表来自固定表集，见证初始在域内且逐表满足 Models。propagate_iff 给出共同模型包含关系双向等价。pending_models 保证队外支持，propagate_stable 得出终域逐表满足 Models。因此按集合包含终域最大。network_scoped 从两类实际行证明全部读取已登记，inference_stable 对任意 Query 实例化稳定性。
- [QueueCheck](QueueCheck.lean) 在 Lean 4.19.0 通过 22 条断言。覆盖反向链、零额度、自唤醒、轨迹、无变化、空网络、空行集、旁路和截短上界。漏登 y 的反例排空后仍可删 x，补全登记则排空时已删。相等与不等同时稳定仍无共同行。十项传递公理检查中投影及分段不依赖公理，其余只见 propext、Quot.sound，队外支持和两项稳定性另含 Classical.choice。

Scoped 不证明来源齐备或真史到 Models 的映射。建表者必须保留未知行与旁路，不能以局部支持发键。未核签九配置接线、跨请求恢复、独立复验或性能，未更新发布清单。
