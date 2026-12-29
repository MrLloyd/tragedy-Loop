# 联合求解的范围与证据

对应 [整合稿](../../openspec/changes/build-joint-protagonist-solver/design.md) 第 1、7 节。[arc42](../architecture/README.md) §02、05、08、09 审查采用 [ADR-017](../architecture/decisions/017-joint-protagonist-solving.md) 的职责，实施和发布分开验收。

## 边界

* ADR-002、006、007 决定正向数学层 F1–F9、G1–G12 与封闭的 Lean 定义是共同前提。四席为 J、0、1、2。支持 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR 的两种公开 d 和 LL 专属流程。LL 的制作省略 d，初见渲染为 null。无单本特规，不含其他人数。
* ADR-009、017、[019](../architecture/decisions/019-choice-order.md) 约束信息。只有 0、1、2 中一席，或明示取得三席授权后的有序三列。每席取 initial 和 messages。另有 [F4 授权选择组串](../math/foundation/state.md#选择分组)。全部记录从零开始，没有步号、菜单、真实制作或后续猜测。授权是本地调用方前提，协议无法鉴别持有者。三列和组串共享同一制作和原始前缀，无私信之间的额外时间戳。不能返回幕后重放或按真相排序。
* 正常轮回的首轮复原整批结束起可查，直到首次进入决战准备或 LL 整组推理的边，或直接终局。包括开局输入的核验、轮初、①④⑤⑥⑦⑨、正常⑧和各种提前出口。首次查询允许已到第二天或以后。答题准备后的发布、推理和答题越界。后续轮初不改变首盘。保留正向九阶段。
* 求解数学层保留 [原始定义](solution-space.md)、[判同](script-key.md)、[逐席规范](observation-solver.md)。在同一条历史上引入制作变量、身份槽、时点状态、来源选择与逐席位置。按项目裁定投影两处私人文字，保留具体仙人限度。候选集合按键取并，不能把一次命中当作该键全部路径。
* 运行依赖从本地协议经新 Lean 求解器指向 Rules.Round.program、Rules.Casting、Rules.Protocol 和通用 Calculus、Space、Finite。读取正式初见、制作谓词、原始域、边和发布。不得从 UI、适配、决策、测试预期、资料导入规则。事实和复算记录只供审阅。无联网服务。
* open 建会话，append 要原受众、版本和扩展后的完整历史，more 继续当前版本，工作额度为正。输出带版本的已验证游戏键与候选片段，partial 可空。contradiction 须有全域证明。invalid、outOfScope、failed 各自拒绝，不改变旧会话。清空进程后只按授权历史重开。

## 正向条款核对

[B 行号和逐卡、FAQ 来源](../math/coverage/sources.md) 对应 [流程原文](../../facts/text/articles/156717aa7f6b1574.txt)。另核 [全阶段稿](../../facts/text/references/308fc73ab869b7c4.txt)，按 [条款索引](../math/coverage/index.md) 和 [模组目录](../math/coverage/catalog.md) 用配置前缀及 R/I/E 号定位每项实例。[制作](../math/foundation/config.md)、[状态](../math/foundation/state.md)、[结算](../math/forward/algebra.md)、[流程](../math/forward/flow.md)、[特例](../math/forward/modules.md) 各自给出前提。表内 Lean 名称在 [Rules](../../lean/Rules) 下，P 表示四席，H 为三主人公。每行叠加 History.publish 的 P 盘面差分和仅 J 的身份变化。无差分时不造消息。

|条款与对象|表达、控制点|发布边界|
|---|---|---|
|B25–117、基础 FAQ 19–35、68–70，制作与初见 F1、F2、F4、F9|CastingWire.decode、Casting.validators、CastingExpr、CastingConditions、Flow.beginGame、Protocol.first|P 公开字段、日历和本模组目录，只有 J 有 secret|
|B120–159，G5、G6 选队长、手下、抽取、商议、复原|Flow.start 1–6、FinaleLayout.orders、DealRestore、DealGive、Round.reset|选区私报 J，字母与手牌各归本人，商议 H，授予 P，正常复原不发决战的“复原”消息|
|B318–328，G5 轮初和①|Opening 10–14、60–62，Placement.arrivals 15–19|幕后参数 J，WM 感应选择给队长，登场依盘面|
|B332–405，行动牌表及 FAQ 35–46、93–99，G2、G3、G6|Placement 20–32、DealPlace、DealMove、DealActions|背与翻开 P，暗置三元组仅原主，跟随 H，禁密选择 J，回收按实例|
|B164–317、409–445、727–764，G1、G4、G7|Forced 33–38、Passage 53、Power、Acts、Friendly 200 起、FriendlyDeclaration、FriendlyEffects|幕后来源 J，声明及拒绝按正式公告，选参和告知按实际受众，未拒即登记，走尽才后处理，拒绝可重试|
|B447–483，全阶段稿 205–274，G8|EventOccurrence 300–303、EventChoice、EventEffects、Event、Passage 41–43|发生与否 P，发生依据 J，效果私参按授权，逐段差分，达到七现象才核其公告，调用不发发生消息|
|B182–315、487–517、646–663，G4、G9|Death、DeathFlow、Passage 45–46、50–54、DuskFlow 500 起、DuskRequests|交替由 P 盘面，强制及替代按实际参数席与差分，未执行交替不补发|
|B487–534、664–703，G9、G11|Cycle 80–83、Round.retireEffects、Flow.duel 90–93|失败、揭示、终局按 P，轮末依据 J，WM 奖励 H，决战内资格、复原、作答、C 推理越过本案截点|

### 缺口、裁定和验收条件

资料按 wiki、lloyd、ricardo 逐字段补缺。全阶段稿有草案性质。资料未明确的语义不能从无消息、空能力或单条轨迹推断。项目公开开关 D 覆盖 FS 默认说明，Q1 题卡取制作名单，Q2 附身取下无版图回库存，Q3 同批同卡同目的地，依据 [裁定表](../math/coverage/index.md)。忽略标题和事件秘密说明、联合授权、六阶段查询及不进入答题均为项目选择。资料没有规定搜索顺序与运行成本。来源索引缺少穷尽证据时只排序；速度、有限复算与传递公理各自单列，不代替覆盖证明。
