# F3、F4、F8 的本地查询

[入口](../../AlgebraMain.lean)固定装配 [Round.program](../../Rules/Round.lean)、extra 和 policy。[协议](../../Rules/Driver.lean)从制作开始，只接受现有句柄和 JSON 值。solitude 取同一已绑定独处式，compatible 取 G2.相容，首答、私信与终局由正式式产生。无在协议端补发的游戏消息。按席位使用 observe，state 仅限全知审查。

- 默认 state 返回 config、now、log。每条边保留 label、messages、after。after 与 now 具有相同形状，含 F3 全部展开列，pc 为具体地址或终局，板面标识与公开名各自保留。完整栈在 stack，冻结量、请求、来源、延迟、完成位和剩余段可从本行继续读取。records 为 [F3 的可读投影](../../../docs/math/foundation/state.md)，tasks 保留来源边和到期点，prev 取最近快照。到期查询不调用结算。
- 给 state 附加 `"layout":"core"` 可按旧 Core 的 18 个字段读取。pc 恢复枚举，leader 为数值，letters 为 ABC 一类的字符串或 null。每个时点都保留 raw 完整行，便于逐字段往返核对。身份表明确列出当前值。工作栈和记录以新公式位置和数学事件为准，不承诺旧实现私有函数帧的字节布局。兼容读取不改变输入标签、消息、步边界或胜者。
- [协议测试](../../tests/protocol.py)使用 [Lean 单步](../../tests/Protocol.lean)对同一配置直接构造预期。另见 [21 局逐前缀比对](queries.py)、[按需分页](performance.py)、[四席与截回](ReviewPrefix.lean)、[双向筛选](Effective.lean)。标签错配由 replay、expand 报从零开始的首差位置。
