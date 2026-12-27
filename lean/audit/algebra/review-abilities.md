# G7、K1–K5 与阶段重返的独立复核

## 从角色资料到数学

先按[资料目录](../../../docs/math/coverage/sources.md)取官方角色及[正文 4.6–4.7](../../../facts/text/articles/156717aa7f6b1574.txt#L409)，再核对 [K 常量](../../../docs/math/foundation/constants.md)、[角色式](../../../docs/math/forward/cards.md)、[G7 与 G8](../../../docs/math/forward/flow.md)和[各配置](../../../docs/math/forward/modules.md)。43 条角色数据中 6 条民间资料不计入。官方 37 张中 4 张无友好，20 张一项，13 张两项，另有 18 项非空特性。逐条实参、目标域与处理见 [link_friendly.py](link_friendly.py)，来源和代入见 [witness_friendly.py](witness_friendly.py)。两表按冻结编号登记 175 项，沿用原分句号。计算项会指向多个实际应用点，目录数量和来源声明单列。

能力编号依据每张卡从一开始的印刷顺序。首次使用按当前有效量比较，AHR 里世界替为有效不安，医生与上位存在的 J 特例仍查有效友好。希望压制所有无视，绝望授予必定，AHR.R6 转换成傀儡。拒绝只按发动卡和有效特性取域。拒绝不给沟通也不记完成，接受先查 LL 沟通和锁胜，未锁才处理效果。轮限双方共享，普通阶段键含使用方。童谣等完成触发取实际完成帧，妹妹先结算成人帧。AI 按公开名查效果，调用不记事件发生。上述结论使用 [B422–445](../../../facts/text/articles/156717aa7f6b1574.txt#L422)、[B636–638](../../../facts/text/articles/156717aa7f6b1574.txt#L636) 和 [B743–764](../../../facts/text/articles/156717aa7f6b1574.txt#L743)。

## 发现与修正

|依据|反例与结果|
|---|---|
|[御神木](../../../facts/data/characters/3f42477befd228cc.json)、B424、B445、[处理记录第 36 行](../../../facts/text/references/07e7322795e9c687.txt#L36)|阶段五无视使 J 必须移交，阶段六主人公仍有独立次数。原第六阶段附加了错误的无视排除。现按存活、日键和对象实物域决定。移交不进入拒绝、沟通或友好完成。|
|B636、G2 无视类并集、AHR.I8 和 I12|原第五阶段只纳入普通与必定，漏傀儡。合法 AHR.R2、8、11 的童谣御神木已有友二且巫女同区，旧版 e17a71f8 在第 32 步拒绝强制标签。G12 改用 G7.无视 的有效大类位。原生程序 a273d25c 在 FS 和 AHR 两例均完成 41 步，五、六各移交一枚。|
|[童谣](../../../facts/data/identities/1e1ed1a606914cc0.json)、[移交双方](../../../facts/data/faq/0b8899afca5a5dd3.json)、[妹妹调用](../../../facts/data/faq/3d4e3ebef5895909.json)、[AI 调用第 38 行](../../../facts/text/references/07e7322795e9c687.txt#L38)|只读初次声明遗漏后段实名选择。AHR.I12 现定义 T₀∪T₁ 与完成时活卡取交，T₁ 在当前友好帧累积，出帧清空。使用真实复活的卡、转附接收者及 AHR 调用中各段明确人选。区域整体效果、自动替代和调用的独立能力不混入。声明、拒绝历史和复活操作的语义保持独立。|

关于 T₁，正文和角色原文给出指定对象与完成时点，两个问答支持双方计入、内外分帧。仙人补选、UP主转附和 AI 事件人选由这些条件合成，没有将它们表述为逐例明文问答。

## 已核对的有限性和收支

原始声明保留各次拒绝。依 [WM 拒绝问答](../../../facts/data/faq/1d4cce2a3c38c8ec.json)与[项目裁定](../../../docs/math/foundation/state.md)，WM 原始拒绝每次使真实槽加一，可产生无限原始前缀。有效域限制使用实质条件与完整键。程序没有加入回合步数上限。

1. [ProgressRevisitRows](../../Rules/ProgressRevisitRows.lean) 证明拒绝重返过程中首段候选不变，WM 改变真实槽数而保留槽的有无。结合 [ProgressRevisitRecord](../../Rules/ProgressRevisitRecord.lean)，拒绝行按实际历史长度落在边后，非 WM 保留槽。固定完成余量时，WM 低于 30 的拒绝使到 30 的差严格降低。其余拒绝使有效候选数严格降低。非相关公告、隐藏原因和来源号都不会解禁。
2. [ProgressRevisitLeg](../../Rules/ProgressRevisitLeg.lean) 和 [ProgressRevisitReturn](../../Rules/ProgressRevisitReturn.lean) 从真实成功边和返回段归纳。接受产生新完成键，御神木扣独立日键。妹妹内调走同一声明域，成人没有再次调用妹妹的友好项。步骤跨七调用、后段、死时及外层返回，若没有返回则不构成重返。
3. [ProgressRevisitAccounts](../../Rules/ProgressRevisitAccounts.lean) 取词典序。五先比较普通任意余数，再比较友好余数。六比较友好余数、WM 差值、有效候选数。九按普通任意余数。轮初附身和答题各自用本项余数。七事件的段数由事件证明处理。定理 `accessible_within` 的前提为程序核验、初始化成功和原始可达状态的位置范围，该前提由总证明装配。
4. [FriendlyRequests](../../Rules/FriendlyRequests.lean) 的 `friendly_ready` 由可达边、库存与名册范围反推六个提交点的请求约束。加筹涉及御神木、友好、异界复活、仙人复活及内外层完成触发。刑警新增护卫要求原先全场无护卫，移交护卫须原持有卡有实物且本批扣一。转移目标必须是实体域内的键，HSA 的虚尸没有加友承接卡。G4 的死时后续由相应独立引理处理。

这些定理证明相应边的约束与有效重返下降。各角色文字与目标选择仍有独立逐项复核，局部代入与从制作出发的合法历史分别记载。

## 复核命令

在 `lean` 目录运行。测试断言不参与规则求值。

```powershell
lake build algebra Rules.ProgressRevisitAccounts Rules.FriendlyRequests
lake env lean --run tests/Friendly.lean domains
lake env lean --run tests/Friendly.lean matrix
lake env lean --run tests/Friendly.lean edges
lake env lean --run tests/Friendly.lean special
lake env lean --run tests/Friendly.lean precision
lake env lean --run tests/Events.lean
python -B audit/algebra/review_abilities.py
python -B audit/algebra/friendly_policy.py
```

- [Friendly.lean](../../tests/Friendly.lean) 的 `domains` 对每个能力独立给出阈值和轮限，布置同区、异区、本人、达限者和尸体。比较整个参数集合，再测阈下、同阶段已用、同轮 J 用过。46 项均通过。`matrix` 在独立输入上分别执行至返回，核对效果和完成次数。另验无对象、合法零效果、内调为空、AI 公开名未中、不可拒和 LL 锁胜。以上是局部代入。
- [review_abilities.py](review_abilities.py) 只提交制作与合法选择。UP主转附与放弃各 101 步，仙人复活再受童谣 145 步，AI 调用空想事件再选次元歪曲 105 步。另有 FS 的 113 步至决战，核对黑猫、临时工死亡、原配与衍生、转校生、神灵、模仿犯和局外人，八题全答对。AHR 另检复制表里配对的两张卡各有两题。
- [friendly_policy.py](friendly_policy.py) 对 6、7、12 人的合法前缀检验手动与必定拒绝、有效分页、升降槽、学者、巫师与强制上升。补充脚本在 12 人的普通与必定两种拒绝历史上，均从第 29 次拒绝后改选不同目标再交叉选择。两条分支各重放到 31 次，核对截回、当前有效候选和四席完整投影。三位主人公观察相等，J 保留自己是否手动拒绝的信息。
