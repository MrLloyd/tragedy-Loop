# 第四层生成票的 JSON 读值复核

依据[原始解空间](../../../../docs/inverse/solution-space.md)、[受限压缩写法的读值桥](../../../../docs/inverse/propagation-schedule.md#受限压缩写法的读值桥)与[第四层六组实例](../../../../docs/inverse/joint-fourth-connection.md)。范围为同一原位置、同一原串及同一主人公授权，保留同一重放和停点。此复核没有修改入口、解码器或任何运行时判断。

## 结论与边界

对 H、F 当前获选位置上的每一个原候选 `j`，取实际写法 `w = j.compress`。在 Lean 4.19.0 的下述源码语义下，解析 `w` 后的正式 `Casting.decode` 给出与生成时完全相同的一行。凡有 `OriginalHistory`，按该行搬回原生成位置，即可用 [FourthModule](../../../Protagonist/FourthModule.lean) 的 `all_origin` 保留选择，再用读回的实际对象交付。即使有别的位置日后会拾取同一原串，这个结论仍逐位置成立。

**内核已验**生成值属于受限片段、压缩工作表的键序重插前后正式解码必成功且同值、任意两个成功解码的逐键判据、实际真原史若漏票则必有具体读值失配，以及任意已拾票上的同史停点。**标准库的压缩和解析对应由下节对指定版本源码逐支证明**。现有导入下，内核不能展开 `Json.compress.go` 与 `Json.Parser.anyCore`。本页不声称内核单独证得任意 `j` 的解析压缩等式。

## 两个域与真实调用

[ModuleJsonFragment](../../../Protagonist/ModuleJsonFragment.lean) 的 `OnPage.fragment` 经 [located_address](../../../Protagonist/Fourth.lean) 取回实际 `Decoded`，对 [Digits.json](../../../Protagonist/CastAddress.lean) 证明 `Wire.Fragment 5 j`。原子仅有 `null`、字符串、`JsonNumber.fromNat`。数组逐项取值，对象从键互异的序列构造，最长容器路径为顶层、名单、卡、来源列、来源对。可选的 `d` 缺席和存在均覆盖。附参由 `CastWire.parameters` 还原九键。日期、来源和姓名不要求预先无重，保留 [CastWire](../../../Protagonist/CastWire.lean) 的查找、过滤和次序。这里没有假定 F2 校验、初始化或初见成功。

[ModuleJsonProof](../../../Protagonist/ModuleJsonProof.lean) 定义证明中的 `Wire.reinsert n`。原子保持，数组逐项递归，对象按 `RBNode.fold` 将每项前插得到的列表调用 `Json.mkObj`。最深层后停止。`Wire.ordered` 取深度五。[ModuleJsonPayload](../../../Protagonist/ModuleJsonPayload.lean) 和 [ModuleJsonDecode](../../../Protagonist/ModuleJsonDecode.lean) 在原树与重插树上都直接展开[正式解码](../../../Rules/CastingWire.lean)。`Wire.successful` 对每个原地址、两种顺序都得 `.ok (CastWire.expected b g d)`。这是对两个成功结果的等式，仍允许后续 `Casting.validate` 拒绝。

对于任意已经解码成功的对象，包括未经生成的原串，[ModuleJsonFields](../../../Protagonist/ModuleJsonFields.lean) 的 `Wire.shape` 从正式解码的每个绑定还原固定行键。它们是 `m, seats, talk, special, loops, days, calendar, d, dProvided, title, y, x, roster`，再接按 `Casting.extras` 顺序的九个 `extra.` 键。`Wire.read_iff` 证明正式解码相等当且仅当这 22 个键全部查找同值。证明利用行键顺序一致且无重，逐项取消表头。`d` 的缺值与 `dProvided` 是两次不同的读取。数组作为完整值比较，保留重数和顺序。

[ModuleJsonTransfer](../../../Protagonist/ModuleJsonTransfer.lean) 将两域接在实际调用处。以下定理均在 `Joint.Fourth`。

|命题|形式化范围|
|---|---|
|`OnPage.encoded`、`OnPage.readback`|仅凭 `OnPage` 取得生成树与键序重插树上的同一成功行。|
|`Ready.ordered_page`|在 `Ready`、`Next`、H/F、原位置与原史前提下，给定下节的标准库对应即可推得 `Delivered`。|
|`Ready.fields_page`|可直接从两个正式成功行逐键相等进入 [CastTransfer.start_transfer](../../../Protagonist/CastTransfer.lean)。使用当前已授权的非 J 列、同一初态和同一标签重放，按 `all_origin`、`send` 和 `Ready.execute` 交付实际读回对象。不能对 J 的私文套用。|
|`Ready.actual_page`、`Ready.missed_page`|只给 `Ready`、`Next`、H/F、原位置和原史，不预设解析结果或两行相等。从原史取实际重读、初态、重放和目标全等，从 `Flow.beginGame` 与 `Casting.parse_iff` 取得已校验行。若漏票，则同一 `j` 属于片段却不满足下节源码对应，且两个成功行在某个明确读键上不同。|
|`Ready.picked_history`|任意实际已拾的票和同串原史直接给出实际解析、`Start`、`Delivered` 和同史 `AtStop`。原文格 U、优先串均无需生成域前提，分别可由 [Ready.original 和 Ready.priority](../../../Protagonist/FourthReady.lean) 的取票条件进入。该结论不能单独证明生成位置会被保留。|

## Lean 4.19.0 源码对应的独立证明

以 `Wire.Fragment n j` 为范围。要证明的源码行为为压缩工作项 `json j` 产生的完整值紧随逗号、数组尾、对象尾或文件尾时，`anyCore` 恰好读出 `Wire.reinsert n j` 并将分隔符或文件尾保留给调用者。对片段构造归纳，容器内再对剩余项归纳。工作表在当前项之后的原有后缀保持不变，压缩不插入空白。这里采用项目指定的 Lean 字符串、自然数和容器运算语义。

1. `null` 消费固定四字符。自然数由 `JsonNumber.fromNat` 取非负尾数和零指数，`toString` 写通常十进制。零由 `nat` 单独取一位。正数首位非零，`natCore` 每读一位将已读前缀数乘十再加位值。归纳得原自然数。后继分隔符不进入小数或指数分支，符号为正，`fromInt` 还原相同零指数值。
2. `renderString` 成对写引号。`needEscape` 的快路只复制不会结束或改变字符串的字节。慢路的引号、反斜线、换行、回车都由 `escapedChar` 的对应分支还原。其余小于 32 的控制符写四个十六进制位，按 4096、256、16、1 的权重读回原标量。其余标量包括斜线及非基本多文种平面的字符均原样写出，`strCore` 逐字符追加。对标量列归纳，内部没有未转义的结束引号，末尾恰消耗一个闭引号。字段名同理。
3. 数组的工作项取 `(elems.map arrayElem).toListAppend (arrayEnd :: is)`，保持数组顺序。末项紧邻 `arrayEnd`，只在相邻两项间产生逗号。读端从空数组起，`arrayCore` 逐项调用归纳结论并 `push`，读逗号继续，读闭括号返回。空数组由 `anyCore` 直接返回。按项归纳得同序 `Array.map`，容量不影响数组的元素序列。
4. 对象的工作项正是 `kvs.fold (init := []) (fun acc k j => objectField k j :: acc)`。这是折叠访问序的逆序，不能替换成最初构造列表的顺序。每项先写键字符串、冒号，再处理值，分隔符同上一项。读端从 `RBNode.leaf` 起，每项按字符串和子值归纳得到对应键与值，在逗号及闭括号两个分支都执行一次 `insert compare`。空对象直接为空树。按已读项归纳，累积树正是 `Json.mkObj` 对同一前缀依次插入的树。因此与 `Wire.reinsert` 构造一致，无需推断它与原树同形。
5. 顶层从空输出和单个工作项起，末端正是文件尾，`Json.Parser.any` 消费全部。故在该源码语义下，对 `OnPage.fragment` 给出的 `j` 有 `Json.parse j.compress = .ok (Wire.ordered j)`。由 `Ready.missed_page` 排除漏票。反方向由 `all_origin` 的 `select_sound`、同一实际解析和原串上的停点双向定理恢复。没有改换原串，也没有借另一位置或其他候选补回。

## 边界反查与复现

对工具链执行 `#print`，`Json.compress` 为调用 `Json.compress.go "" [json j]` 的定义，`Json.parse` 为 `Json.Parser.any.run` 的定义。递归核心分别显示 `opaque Lean.Json.compress.go` 与 `opaque Lean.Json.Parser.anyCore`。源文件中字符串、自然数、数组、对象的递归核心也用了 `partial`。因此不以定义化简、布尔原生比较或新增公理替代上面的对应。

实际 `#eval` 反查结果只作检错，未作为证明输入。

- `CastWire.asJson (1,"title","note","event","actor")` 的原根键是 `note`，重插及读回根键都是 `secret`。卡 `CastWire.encodedCard "k" (some ⟨"front",some "back",[("A",5),("B",2)]⟩) none` 的根键从 `origin` 变为 `role`。直接假设原树和重读树相等会失败。
- 片段外的 `Json.num ⟨10,1⟩` 压成 `1`。原值的 `getNat?` 报错，重读却为 `.ok 1`。故禁止将任意 JSON 当作所列生成值。
- 日期取 `10^90+1`，字符串依次包含零字符、引号、反斜线、换行、回车、制表符、分号、汉字、补充平面字符和斜线，重读的日期和标题均与原值一致。

在项目根的 PowerShell 使用以下命令复核。构建 `Protagonist.ModuleJsonTransfer` 通过。逐条 `#print axioms` 仅见 `propext`、`Classical.choice`、`Quot.sound` 的子集。

```powershell
$env:Path=(Resolve-Path .tools/lean-4.19.0-windows/bin).Path+';'+$env:Path
Set-Location lean
lake -f protagonist.toml build Protagonist.ModuleJsonTransfer
@'
import Protagonist.ModuleJsonTransfer
open Joint.Fourth
#print Lean.Json.compress.go
#print Lean.Json.Parser.anyCore
#print axioms OnPage.fragment
#print axioms Wire.successful
#print axioms Wire.read_iff
#print axioms OnPage.encoded
#print axioms OnPage.readback
#print axioms Ready.ordered_page
#print axioms Ready.fields_page
#print axioms Ready.actual_page
#print axioms Ready.missed_page
#print axioms Ready.picked_history
'@ | lake -f protagonist.toml env lean --stdin
```

所查源码在 `.tools/lean-4.19.0-windows/src/lean/Lean/Data/Json/`。以下为本机各文件的 SHA256。

|文件|SHA256|
|---|---|
|Basic.lean|`796E7F1EF70B5679095EAF261D572086A3688B60CAC5D342F17BA3C95F96F577`|
|FromToJson.lean|`14EEC99CA873ADFF210FC5A9AD7849919DF4FA9DDBF97A0319185D53EBA5C969`|
|Parser.lean|`F9F691A046004BE29208E429018B0BF5387961EC9C9C3658D3C41C4C582E681B`|
|Printer.lean|`C096421B2D89078A3856914242496C7F3F84F3E5C2B87624792CA9B442A24AC8`|

若生成构造、最大嵌套、读字段、权限或工具链变更，须按[原读值桥](../../../../docs/inverse/propagation-schedule.md#受限压缩写法的读值桥)重核适用范围，超出已证范围时不得沿用提前跳过。
