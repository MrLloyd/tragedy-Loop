# 联合制作、槽支持与回传的实现核查

对应整合提案 3.2、3.3、5.1 及 6.1 中的制作前提。[数学证明](joint-casting.md)和[逐席及传播证明](joint-proof.md)在实施前分别经[反向核查](joint-review.md)。本文核对执行层，审查范围不含 ②③ 的代入定理。验收依据为 [arc42 第 02、05 节](../architecture/README.md) 和 [ADR-017](../architecture/decisions/017-joint-protagonist-solving.md)。

## 复算与结果

从仓库根用 PowerShell 运行，使用独立配置。后四个程序只读夹具或现场生成小图，任何断言失败都以非零码退出。

```powershell
$env:PATH = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ";" + $env:PATH
Push-Location lean
try {
  lake -f protagonist.toml build Protagonist.Canonical Protagonist.Propagation
  if ($LASTEXITCODE) { throw "构建失败" }
  $env:LEAN_PATH = (Resolve-Path .lake/build/lib/lean).Path
  lean audit/joint/CastingProof.lean
  if ($LASTEXITCODE) { throw "定理核查失败" }
  foreach ($n in "MatchingCheck","CastingCornerCheck","PropagationCheck","CastingCheck") {
    lean --run "audit/joint/$n.lean"
    if ($LASTEXITCODE) { throw "$n 失败" }
  }
} finally { Pop-Location }
```

|核查入口|结果和口径|
|---|---|
|[CastingProof](../../lean/audit/joint/CastingProof.lean)|`Matching.assignment_iff`、`Matching.enabled_iff_late_filter`、`Make.assigned_pages_iff`、`preparation_pages_iff` 的传递公理只有 propext、Classical.choice、Quot.sound。`Support.propagate_iff` 只用 propext、Quot.sound。后两条制作定理在审计文件导入实际定义后证明。|
|[MatchingCheck](../../lean/audit/joint/MatchingCheck.lean)|3×3 全部 512 张图，对每图把开关两值的所有非空地址与全排列逐行过滤比对，247 图可行。逐一撤掉返回满匹配中的 741 条边，228 次可修复，513 次失败。热修复及冷重算逐次核对完整边证人或严格割，均与全排列可行性一致。库存 [0,0,1] 另测 64 张图。|
|[CastingCornerCheck](../../lean/audit/joint/CastingCornerCheck.lean)|FS 4 人 4 槽，第 0、24 页换当事人，第 96 页换来源写法。第 0、96 页键同，前两页键不同。仙人 X=0 和 X=2 可分别命中，键不同。另含候场、隐藏文字、树形、来源截顶及例外，见下。|
|[PropagationCheck](../../lean/audit/joint/PropagationCheck.lean)|读取 same、spent、miss、alternate、cross 的每个单席和授权三席，共 20 项。逐条重算删值前的可用行、逐步核对记录，枚举局部来源的联合行验证可行行均保留，回退后重算父域。对正式第 4、14 边另测席 0 的中途截断。|
|[CastingCheck](../../lean/audit/joint/CastingCheck.lean)|按 [tests/configs.json](../../lean/tests/configs.json) 的初区和日历形成九个制作层输入，限度 4。按 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL 依次加载 15、210、280、210、210、210、390、210、390 个结构。首次通过正式 F2 的地址分别是 0、1、2、1、25、3、0、0、1。仅测制作族，未用这些地址作为公开搜索提示。|

### 对应代码和可重放反例

[Matching](../../lean/Protagonist/Matching.lean) 的 `assignments` 先对整图验割。每个 `atIndex` 头行经 `supported` 取得允许类型，开关启用时对原图运行 `repair`，把所得占用 m 传给固定首行后的 `rejects ([a]::rest) stock m`。后者再次进入 `repair`，只撤销失效边再增广。例中行域从 [[0,1],[0,1]] 缩为 [[1],[0,1]]，原占用 (槽0,行0)、(槽1,行1) 必须经行1让位，返回 (槽1,行0)、(槽0,行1)。若失败，最终据以拒绝的是重新计算的 `strictCut`。对任意旧匹配甚至错误的搜索提示，`survives` 和 `keeps` 保证有证人的分配不会被这样的割拒绝。未证严格时保留，由余行匹配继续核验。

四行各四边的非空地址 24，固定首行后 6，父域仍为 24。行域 [[0,1],[0,1],[0,1],[2,3]]、库存 [0,1,2,3]，返回割 [1,0]。前三行每条可用边均落在该集合内，容量只有 2，故族宽 0，完整分配物化数 0。统计只计实际返回的完整分配，不能拿混合基数的地址上界当分配数。性能开关的逐键输入和测量另见[基准记录](../../lean/audit/joint/bench.json)。

[Casting](../../lean/Protagonist/Casting.lean) 的 `Make.assign` 先编址分配和当事人、附参，写法排列随后展开。`assigned_pages_iff` 对任意图、库存、开关和附参族给出地址存在当且仅当存在满足重数和边条件的槽列、对应附参以及逐槽写法。即使槽族大小为 0，按 `assignment_iff` 也无可行列。`labels_size` 用置换等长证明交错上界。`preparation_pages_iff` 把成功的槽表加载、首盘候补名单、执行分支与混合编址连接起来。生产排序会调整计划表次序，`assemble_exact` 对任意传入表成立。

独立的角落检查还包含以下制作。

- FS 常驻医生、职员，另有第二轮神灵和第一日或第二日转校生。两份制作均以转校生为第一日当事人。只用同一段开局十条原始标签分别调用正式步，首盘均只见两名常驻者。第十边后只有前者见到转校生在学校，`intake` 恢复的首盘仍相同，整列已不同。去掉两名候场者时少于四槽，直接为空。
- BTX.R2、R8、R11 的传谣人合计超限，只有一槽，带两项贡献，两种显写次序及省写三者均保留。MC.R5、R7、R9 的亲友恰达上限，仍是两种来源各一槽，每槽只能显写自己的来源。
- BTX+ 先把模仿犯复制为普通平民，再以模仿犯为 t，F2 接受。LL.R4、R7、R9 追加主谋，同时给局外人主谋，二者来源重数为 1 和 0。AHR 的模仿犯复制医生的 (强迫症,关键人物) 通过，复制女学生的固定爱丽丝被拒，不能跳过实际持有人属性。
- LL 的同次字母冲突另由[协议检查](../../lean/audit/joint/protocol.py)的 `exercise_errors` 从 ABC 和 BAC 两份合法发布拼出 AAC。[正式夹具复核](../../lean/audit/joint/fixtures/review.py)按六个正式抽取域检查，每个单席固定字母各有两行，联合 AAC 没有对应行。

## FS 的回传与边界

[Propagation](../../lean/Protagonist/Propagation.lean) 仅从 `intake` 接受的规范视图构造关系。首列是指定单席或授权联合的席 0。读取首盘、轮、阶段、角色位置和死活，均为每席同批可见的公开差分。识别条件只在 FS.R3 且 X 恰为 [FS.R6] 的主谋边启用。首盘允许大小姐、医生、护士、职员、男女学生和神灵，候场另允许转校生与神灵。任一友好声明使该段不前移。其他角色、身份、主副线分支按原域保留。

检查 [History.panel/delta](../../lean/Rules/History.lean) 及 [Forced](../../lean/Rules/Forced.lean)、[Power](../../lean/Rules/Power.lean)、[Acts](../../lean/Rules/Acts.lean)。盘差只发新旧不同的键，计数仅显示正数，归零时发撤下。白名单内⑤没有版图密的扣除或转移，故提交前已在⑤时出现的数值行恰为正增长。`consume` 使用行更新前的阶段、位置和轮号，从而排除④结算及换轮清筹。此推论依赖白名单和完整历史，不能泛用于其他模组或含扣减的阶段。[Dusk.origins](../../lean/Rules/DuskRequests.lean) 的额外发动区只适用于大人物或 UP主，已排除。主谋、R6 之外的强制或任意能力无此版图加密。选择 R6 后 `actDone` 按轮累计，换轮清理，不能把两轮的限次合并。

|输入|提取的学校同区存活者|变更按实际顺序|常驻四人首组分配|
|---|---|---|---|
|same|轮1 {大小姐}，轮1 ∅|删 ⑤#1 同区。轮1 流言四起至多一次，删 ⑤#0 流言。首日只能同区，删医生、护士、职员、神灵和转校生的主谋边|6|
|spent|轮1 {大小姐}|仅一天，没有理由排除第二种来源|24|
|miss|轮1 {大小姐}，轮1 {大小姐}|两个时点分别有局部支持，不作额外全局推断|24|
|alternate|名单含大人物|关闭这项收缩，保留领地替代解释|24|
|cross|轮1 {大小姐}，轮2 ∅|只删 ⑤#1 同区。轮次不同，不删 ⑤#0 流言|24|

上述计数使用真正的 `restrictSlots → Make.roles`，固定无候场、四卡四槽，取第一组非书写坐标，不把所有书写排列算成新分配。删值记录逐条核对，重复从 spent 父域计算仍为 24。另在其他主线、副线和非主谋面验证不收缩。正式第 4 边席 0 的消息从 4 变 6，第 14 边从 9 变 11。中间长度 5、10 各在前态尚未命中、后态已不符前缀，不能拆开当停点。

数学上的 `Models` 前提取任一原证人的主谋及每次增长的真实来源。各来源表有包含对应值的一行，同轮的任意一对也有允许行。将这些值合成 v 即满足所有关系且在初始域内，故 `propagate_iff` 可用于 `inference`。交叉反例 miss 表明局部支持并不代表一个完整联合解释。两个时点分别都有同区替代，但若主谋另有其人，两次都会被迫使用 R6。程序保守保留待核，实际发布还需正式重放。

## 对 Interpretation 三项前提的独立复核

核查 [Equivalence](../../lean/Protagonist/Equivalence.lean)、[Canonical](../../lean/Protagonist/Canonical.lean)、[Input](../../lean/Protagonist/Input.lean)、[Schedule](../../lean/Protagonist/Schedule.lean) 与 [GameKey](../../lean/Protagonist/GameKey.lean)。`union_iff` 的 Lean 命题含 `Interpretation p` 参数。以下给出该参数中三项在正式入口的数学核验，未将它们改称无前提的 Lean 定理。

**发现并消除的反例。** Lean 4.19.0 的 Json.obj 底层是 RBNode。运行时 `==` 逐键比较对象，但 Lean 命题中的 `=` 还比较树形和颜色。原先在原对象上只覆盖两类文字、补齐附参的做法，不能保证 `Structural p r (eraseText c)` 中的等号。反转所有键插入顺序得到同字段、异树形的合法输入即可重现。现在 `eraseText` 使用同一构造顺序重建最外层、日历行、名单行、身份和附参五类对象。原始证人侧显式取 `Json.parse w = .ok c`，避免把手造不合红黑树查找约定的内部值当成原始输入。测试按字段比较并另验各层红黑树有色前序及空结点标记，覆盖 FS、BTX、BTX+、LL，含 LL 没有 d 和模仿犯空面。

### encodable

对任意 `Structural p r c`，即使稍后 F2 拒绝，构造出来的对象只用上述五类固定、各自不重名的键。所有内层数组元素为同类记录、字符串、自然数、空值或有序二元数组。按生成时传给 `Json.mkObj` 的字段顺序写，没有 d 就省略它。每个字符串逐个 Unicode 标量写，双引号和反斜线转义，U+0000 至 U+001F 用四个十六进制位的转义，其余可直接写原字符，非 BMP 也直接写。自然数用无多余前导零十进制。Lean 库 `Lean/Data/Json/Parser.lean` 的 `strCore` 逐字符累加，`natCore` 按位乘十加数字，所得数值与 `toJson Nat` 一样为非负尾数和零指数。数组左到右追加。每个对象从空树起，`objectCore` 和 `Json.mkObj` 同样按写出的顺序执行 `insert compare`，逐次插入后树相等。对记录嵌套归纳即得结构相等的 c。这里使用存在一份这样的输入，不假定 `Json.compress` 输出会保留树形。

### production

此项只对受理且由 `makePlan` 生成的计划主张。原始输入必须解析成功，`Start` 给出 F2 和初见一致，`exactView` 给出整条可达历史相等。伪造首盘、错席、更新到一半的历史若无证人，该蕴含没有可用前件。

1. `intake` 保证至少一列，每席有手牌。[开局 6](../../lean/Rules/Flow.lean) 在此之前把初始空位置改为 [restoreLoc](../../lean/Rules/DealRestore.lean) 的完整到场位置，阶段改为轮初。角色名各异，清死。正式 `publish` 的轮初消息不含事件、终局或 C推理，故先有盘差，再有本人手牌。任何较早的轮前、队长、手下初区和 LL 抽取均不产生轮初阶段。因此 `Query.rows` 取首个手牌前首次含该阶段的整张盘差，`Query.seed` 逐项还原全部已现者。转校生在复原后登场，神灵迟于第一轮时未现。二者在目录中只有学校和神社各自唯一初区，时点按 F2 在范围内。手下把实选区留给正向边，其制作 `origin` 仍为空。其余卡名初区完全恢复。`rankedSeed` 只把一个谓词的正反两份拼接，保留重数，名单顺序随后有全排列。
2. 初见日历按日排序，F2 保证日期互异，故按日查表并按原日期排列可恢复原序。逐日真实事件、群众区、候场当事人、MZ.E3 任意公开名以[制作证明](joint-casting.md)的目录条件取回。主副线、b、y2、added 按 `Make.structures` 取回。`makePlan` 优先 FS 的重排也用同一谓词的正反分区，保留每个结构。槽表加载在点 0 使用 F2 的完整读集。
3. 对每一普通行取其原始完整面及经 F2 推定或显写的来源袋，按重复槽容量选取，未用行填平民。上述传播只删无原证人的边。按域大小排序只重排姓名行，`assigned_pages_iff` 给出对应槽及书写坐标。目录同面在合计超限时所有槽共用同一袋，否则每个袋是单项，故 `writing` 在这里用来源列表相等检查能正确识别唯一袋。显写任意排列均可恢复，局外人、模仿犯单独取回。
4. BTX+ 无普通平民时，局外人的身份目录不含平民，模仿犯也不能复制出平民。反之普通平民不因复制消失，故 `p.slots.length < ordinary.length` 恰判断是否需要 t。名单除局外人均列为候选，允许先复制平民的模仿犯，正式 F2 再验。其余附参按出现条件取回。取界为原仙人限度，无仙人取 0，任一更大层都包含原值。未给出的可选附参由解码和归空函数同读为空。d 的出现性单独由 F9 固定。
5. 在这些坐标写出的日历、名单、来源、有序 X 均保留原数组次序。标量自然数经 `getNat?` 后恰为 `toJson Nat` 的形式。除上述补齐项外，每项按正式解码所读的字段写回。各对象与 `eraseText` 插入顺序相同，由前述逐层树形论证，在每个足够大的层都有 `Structural p r (eraseText c)`。

### privateText

键对标题、秘密说明均无读，附参逐键缺失和空值同取空，名单与日历在 `eraseText` 中不改序，故 `gameKey` 不变。反向检索 [CastingWire](../../lean/Rules/CastingWire.lean) 的 title 和日历尾项，只有制作解码及 J 秘密初见保留这两类私人文字。F2 类型合法性允许空串。可达控制中的日历读取只按日期、事件、公开名、公开说明及当事人使用，逐个根的复查见[文字还原](joint-proof.md)与[独立反推](joint-review-casting.md)。因此起始状态除了这两类文字相同。每个原标签在两侧的合法域、读取结果和写入一致，同步归纳当前、冻结及既往状态中两处文字之外的相等性，逐席可见消息相同，得到相同标签列的合法重放和完全匹配。任意被接受的原 Json 即使有不同键排列，也只通过按键查值进入制作解码。

本项复核没有把搜索命中率、地址宽度或五个场景的样本当作上述前提。生成前提、原始边、发布时的 F2 完整检查与逐席重放缺一不可。

## 增广邻接位集合的独立复核

本节是表示变更前的独立证明与反例检查。只涉及求解器内部 [Matching.repair](../../lean/Protagonist/Matching.lean) 的单位副本邻接表示。适用任意有限行域、库存、已访问列和同一库存上的旧占用。输入观察、制作语义、身份来源、容量、正式合法性与发布条件均沿用[制作证明](joint-casting.md)。下面把位集合直接对应到普通分配矩阵，再检查增广选择的次序。

设库存长度为 n，给每个库存位置 k 独立编号，0 ≤ k < n。第 i 行允许的副本号是按库存次序扫描时满足库存值属于该行的全部 k，记作 Aᵢ。它是 0 到 n−1 的严格递增子列，值相同但位置不同的副本仍有不同编号。对任意自然数列 X，以空列编码为 0，首项 s 与余列编码的按位或为 (2^s) OR B(余列)。对 X 归纳，0 的各位皆空，2^s 只含第 s 位，按位或在第 k 位取逻辑或，故 testBit(B(X),k) 成立当且仅当 k 属于 X。反向按 0 到 n−1 升序取置位者，对 Aᵢ 恰得原列，任意 k ≥ n 的位均空。于是每条矩阵许可边仍能且只能使用原有的单位副本，原满流可原样放入，位集选出的满流也能逐边收缩回原矩阵，各列重数不变。

对任意已访问列 V，升序只取置位且 k 不属于 V 的编号，逐项等于原 Aᵢ 删去 V 后的列。空行或越界行按零位集处理，旧占用逐项保留判据相同。对增广剩余步数归纳，零步返回同一失败与 V。正步的剩余列相同，首个空闲副本、无空闲时的首个已占副本、原持有行都相同。递归后成功时覆盖同一条占用，失败时带同一扩大的已访问列重试，故结果占用和已访问列次序均相同。再按补空行次序归纳，热修复、从空重算各自保持原结果。失败时按原库存把访问编号取回值，仍须以原行域和容量复验严格割。由普通分配引理及固定边引理，两方向均不改变可接受赋值。

反例检查限定了此结论的条件。

- 库存 [甲,甲,乙] 中两行只许甲时均应看到第 0 和 1 位。按身份值合并为一位会误报容量不足。重复许可词不应把同一位置变成两个副本。
- 空库存、无邻边和仅有末位 n−1 的行分别检验零掩码及半开区间。第 64 位以上仍须可读，不能截为固定宽度字。升序回读不会还原任意乱序列或有重复编号的列，调用点的库存逐位置扫描保证了必要前提。
- 允许 [0,1] 时如果 0 已占而 1 空闲，须优先选 1。若首次探查 0 失败，重试必须沿用递归返回的全部访问号。不同增广起点应重新清空已访问列，不能跨行永久抹去邻接位。库存缩短或重排后须按新位置重新编号，不能套用旧掩码。

在这些条件下表示等价成立。本节核查不替代变更后 Lean 位测试定理、实际调用点或小图回归。

### 位集合实装复验

[Matching](../../lean/Protagonist/Matching.lean) 在 `repair` 中用 `stock.zipIdx` 为单位副本编号，按行取许可位置并以 `mask` 存放。对旧匹配按相应行的位值筛查，无效行用 0。`augment` 以 `List.range stock.length` 和本次递归的已访问列调用 `remaining`，先查空闲副本，回退时继续使用递归返回的已访问列。每个新的补空行从空访问列开始。库存缩减后重新进入 `repair`，不延用旧编号。

[CastingProof](../../lean/audit/joint/CastingProof.lean) 复核 `Joint.Matching.mask_iff` 及 `Joint.Matching.remaining_iff`，传递公理均只有 propext 和 Quot.sound。前者对任意自然数列和位号证明置位恰为成员关系，后者对任意宽度、行、已访问列证明剩余项恰为界内且未访问的许可副本。实际两处扫描按同一个库存位置升序，因而同时保证先后次序。[MatchingCheck](../../lean/audit/joint/MatchingCheck.lean) 在变更后重跑全部 512 张小图、741 次撤边和 64 张重复容量图，结果与上表相同。另用 70 个单槽检验空库存、重复许可、末位、第 64 与 69 位强制换路及不可修复的割 [69]，均通过。特殊制作和二十组授权回传检查亦通过。
