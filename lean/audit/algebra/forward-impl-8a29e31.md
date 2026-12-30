# 正向实现独立复验 · 8a29e31

**结论**　在抽查的正式分支中未确认规则实现错误。发现两处可复现的验收漏检和两项覆盖限制。漏检反例针对断言，不能据此认定程序已有泄露或重复公示。全部保留待处理，未改实现、规则、测试或清单。

## 发现与首差

下文步号从 1 起，初态为 0。源文件行号从 1 起。

|严重程度与状态|发现、影响与定位|复现或补验判据|
|---|---|---|
|中，已复现，待补验|[recalc.py 130–146](recalc.py#L130) 在选参边比较整列，但末次选参到结束只验组串、消息前缀和存在无现象。额外的非选择消息可能泄露另一席参数。|以 MZ 顺序支第 138 步为界，保留原列，下一步给非收件席插入一条含医院的额外信息，再发无现象。首差在新增消息，组数不变。应逐步比对全部允许的后缀和受众。|
|中，已复现，待补验|[recalc.py 74–83](recalc.py#L74) 对盘面参数取集合，另验位置表。能检出后一步重报前两人，不能排除同一消息内重复行或发错目的地。|HSA 第 40 步保留正确状态，只重复大人物的位置行。首差在第 40 步盘面载荷，角色集合仍相同。应按 F4 行结构比较角色、区域和重数，并核对第 41 步跟随回执中的卡名。|
|中，静态覆盖缺口，待补验|⑤的[见证 2290](witness-index.tsv#L2290)指向 [force 582–591](ReviewScenarios.lean#L582)，胆小鬼例只验医生去神社的 moves。[绑定检查 211–228](bindings.py#L211)检查拆分形式及阈值，单凭这些检查不能保证使用当批视作起点。|按[领地 FAQ 8–9](../../../facts/data/faq/0d96537460e801e6.json#L8)构造局部代入。令从者在领地，大人物实体在别处，从领地发动且终点异于实体位置。若漏传起点，首差是跟随域失去大人物。再加另一合资格实移时，首差提前至齐参步的公示表。未证此双目标组合制作可达。|
|低，已界定范围，待扩展|[independent.py 79–88](independent.py#L79) 默认只取前 19 局。[路径集 612、637](paths-6c4ffd06fd.json#L612)的 FS 附加局、新增转校生未进入同版 19 局独立复算。|按 case 与 path 比较，首个缺项是第 20 局。两局有路径对照，不能按独立逐边复算计入。|

**断言实验**　用 Python 标准库 ast 从原脚本提取第 82、144、145 行断言表达式，分别代入盘面参数「大人物、大人物、大小姐」与期望集合「大人物、大小姐」，以及原列「选择学校」后接「额外信息医院、无现象」。三式均返回真。这里只测谓词，未生成合法引擎日志。第一个例子中的原列可换成任意席位自己的合法前缀。两处结果均限于该补充脚本。

## 从事实到执行与输入

依据 [arc42 §§02、05、09](../../../docs/architecture/README.md) 及 ADR [002](../../../docs/architecture/decisions/002-math-layers.md)、[006](../../../docs/architecture/decisions/006-executable-model.md)、[007](../../../docs/architecture/decisions/007-rule-algebra.md)、[009](../../../docs/architecture/decisions/009-seat-status.md)、[019](../../../docs/architecture/decisions/019-choice-order.md)。审查对象是制作与标签到合法步、消息和胜者的正向关系。[入口第 3 行](../../AlgebraMain.lean#L3)装配 [Round 27–36](../../Rules/Round.lean#L27) 的节点、表达库和有效策略。未发现抽查分支依赖 UI、求解器或决策器。事实按[来源顺序](../../../facts/canonical/source-policy.md)读取，分组、拆报、提前登记及⑤控制权依项目裁定。

### 选择与隐私

[双临时工 8–9](../../../facts/data/faq/bd92ec86ba1479f6.json#L8)要求各自指定后同时结算。[F4 115 起](../../../docs/math/foundation/state.md#L115)另规定每步对各授权席数选择回执，删全零向量。[EventChoice 84–98](../../Rules/EventChoice.lean#L84)按冻结分量发回执，[Protocol 103–132](../../Rules/Protocol.lean#L103)逐步投影计数。跟随不计入选择。[History 146](../../Rules/History.lean#L146)仅给 J 初始制作信息。[Driver 126–144](../../Rules/Driver.lean#L126)联合授权缺省假，单席只取本人。state 是可信主持接口，未核验房间身份认证。

从[事件输入 1、15、85、99](../joint/choice-events.jsonl)重建标签，按 [recalc 109–145](recalc.py#L109)交换两半非自动选择，核对[记录 108–193](recalc-6c4ffd06fd.json#L108)。

- MZ.E7 第 134、138 步席 2 先学校后医院，反序首差在 134 的本人消息。两支均为 (001)(001)，齐参第 134 步即 (002)。若按参数数或最终盘差判同就会丢失组界。
- LL.E2 两席均选女学生。第 136 步 J 指派标签先有差异，主人公组仍空。第 140 步才首次分出 (100)、(010)、(110)，前两支第 148 步再补另一席。单看席 0 三者均只新增 (1)。[补充脚本 47–58、121–128](recalc.py#L47)还查单席删零、初始私密字段为空和非法受众。

### ④⑤⑦实移

[从者 18](../../../facts/data/characters/ff7a5b572d8e564f.json#L18)与[孤守 8–9](../../../facts/data/faq/00443cb113e9a719.json#L8)对应 [G3 61–66](../../../docs/math/forward/algebra.md#L61)。[DealMove 27–62](../../Rules/DealMove.lean#L27)先从活保护对象筛冻结同区且实体实移者，空域用单个空值自动结清。跟随替代自身命令并再验禁行。[History 40–42](../../Rules/History.lean#L40)前后各取自己的公示位置，内部 loc 仍可保留冻结盘。

- ④ [Placement 72–76](../../Rules/Placement.lean#L72)方向批先结清。[MZ 63 起](../joint/choice-visibility.jsonl#L63)按脚本第 68 行改第 58 个标签为横移。第 61 步二人已到学校，从者仍在都市。第 62 步两种跟随均到学校，单看终点无法检验选人。
- ⑤ [Forced 21–29、57–84](../../Rules/Forced.lean#L57)从本次齐参同时写 moves、origins，并向拆分判定传同一 origins。⑦ [EventChoice 49–55](../../Rules/EventChoice.lean#L49)及 [Event 33–58](../../Rules/Event.lean#L33)在多选时先报，提交时清表。[HSA 53 起](../joint/choice-outside-observations.jsonl#L53)第 40 步大人物到医院、大小姐到学校，从者留都市。若从公示盘重算同区，第 41 步两标签都会丢失。两支[存档 41–84](recalc-6c4ffd06fd.json#L41)分别到医院、学校。

### 拒绝、调用与终局

- [WM FAQ 8–9](../../../facts/data/faq/1d4cce2a3c38c8ec.json#L8)允许重试并再次加槽。[G7 70–78](../../../docs/math/forward/flow.md#L70)与 [FriendlyDeclaration 88–144](../../Rules/FriendlyDeclaration.lean#L88)相符，拒绝不写完成或沟通，接受边登记。[输入 81 起](../joint/choice-outside-observations.jsonl#L81)第 38、41 步同为男学生对女学生声明，39、42 自动拒绝，存档槽为 1、2。若第一次误耗次，39 即可见，随后重试可能消失。[Friendly 71–81](../../Rules/Friendly.lean#L71)巫师可选升槽条件含无结束要求且无赢家，未动态复测。
- [AI 卡 20](../../../facts/data/characters/6bcb295b44e53184.json#L20)通常由队长代选且调用不算发生。⑤傀儡例外按 ADR-019，[EventLayout 96–100](../../Rules/EventLayout.lean#L96)先判 AHR、调用、⑤，[EventChoice 25–48](../../Rules/EventChoice.lean#L25)插入余段并累计显式目标。[输入 29 起](../joint/choice-outside-five.jsonl#L29)第 40 步原为席 0，改组及参数首项为 J，目标仍医生。[脚本 95–106](recalc.py#L95)验旧标签拒绝、第 34 步登记、第 39 与 40 步主人公观察相同、第 47 步医生死且未登记发生。未逐个重演嵌套事件。
- [G11 143–152](../../../docs/math/forward/flow.md#L143)对照 [Dusk 20–39](../../Rules/Dusk.lean#L20)、[Cycle 86–111](../../Rules/Cycle.lean#L86)、[Flow 54–64](../../Rules/Flow.lean#L54)和 [Finale 93–108](../../Rules/Finale.lean#L93)。手代无锁胜、失败、余一轮的 WM，槽 3 续轮，槽 4 按 d=0 给 J、d=1 进决战。未失败先胜。LL 另查资格与 C 推理。普通答错给 J，末题答对给锁定参与席。[LL 两局 530、590](paths-6c4ffd06fd.json#L530)存档胜者分别为 0、1 两席和席 2，仅作结果对照。

## 本次实际执行及边界

1. 用 Python 3.12 标准库只读重算 [release](release.json) 所列源码 426、输入 1998、记录 15 项原始字节 SHA-256，全部吻合。清单自身摘要与[正式记录](official-931c8fd1c8.json) manifest 一致，程序摘要表一致。未重算二进制。工作树 Git 元数据在目录外，未独立确认 HEAD，8a29e31 为任务标称。
2. [表达图](expression-graph.json) 556 个根，export 与[审阅记录](review-6c4ffd06fd.json)一致。[绑定](binding-index.tsv)与[见证](witness-index.tsv)各 2477 唯一键且相同，绑定第八列式与节点引用均存在。见证表摘要吻合，5764 个 Lean/Python 行号均含所列入口名。抽查两表第 100、286、947 行的 AI、从者、孤守。见证分类为局部代入 1367、静态核验 869、合法历史 135、定理 77、构造 29。名字命中不证明实参或语义正确。
3. [原输入](../isolated.json)摘要与路径集一致。21 局共 2065 步，issue 均空，四席对照标志均真。前 19 局与[独立记录](independent-6c4ffd06fd.json)逐项比较局键、步数和日志摘要，覆盖九配置 1824 步。按 [recalc 19–45](recalc.py#L19) 的制作与标签序列化方式独立重建 12 条补充输入，长度和 SHA-256 全部相同。摘要不含完整逐步响应，文中运行结果取自已有记录或标明的脚本断言。
4. 按任务未构建、未启动引擎、未重复严格验收。未穷举制作、合法域、全部私信组合或长程终止，未重验 Lean 证明、求解器或分席服务。本报告只界定有限核对范围。
