# 成功行后缀共享的隔离复验

2026-12-30。依据[限定核签](../../../../docs/inverse/joint-reuse-row-suffix-signoff.md)与[独立复审](../../../../docs/inverse/joint-reuse-row-suffix-review.md)，仅交付 [StepReuse](../../../Protagonist/StepReuse.lean) 的未中格差量、[专项](SuffixCheck.lean)与本记录。未启用。

## 版本与复现

Windows x64，Lean 4.19.0，6caaee842e94。根目录 PowerShell 使用 PATH 中的工具链。

~~~powershell
Set-Location lean; $env:LEAN_NUM_THREADS='2'; $env:TMP=$env:TEMP=(Resolve-Path .lake).Path; lake -f protagonist.toml build protagonist
lake -f protagonist.toml env lean audit/joint/reuse/SuffixCheck.lean
~~~

修改前以[原检查脚本](bucket-chain/check.py)的 sources 核对 446 个 Lean 源与配置及分桶 EXE。修改后同口径比对文件集和逐项摘要，仅 StepReuse 变化。两次构建均完成 214/214，第二次复用未变依赖。

|SHA256|分桶基线|隔离候选|
|---|---|---|
|StepReuse.lean|7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1|20528eb481449981d671651847f0881271998fd89b30712e39028536c2d899d4|
|protagonist.exe|8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7|c8def8d5b8defac6180a5eefdc5bb33ca1629d263e091f6724bf5586f7720f23|

## 证明与代码对应

- 1.1、1.2 依[原定义](../../../../docs/inverse/solution-space.md)取四席九配置、本人或明示三席、同串同史授权消息和选择组。依架构 02、05、09 与 ADR-002、005–009、017–019，正式正向仍独占合法步和发布。只用假设路径已有的两个行值和日志，不增加规则读点、外部数据、传播或权限。Q400 的同时事件不改变项目约定的组序。
- 1.3 mismatch 证明单边空当且仅当异长。每次递归两行各短一。longest 的 Cut 取最小 d 使两行 drop d 相同，故 k=N−d 最大。whole 等价于整段相等，used 等价于 d<N。origin 在已选时给新行 take d 接旧行 drop d，否则原返新行。value 擦去来源。这里证明位置与值，地址不在 Lean 等式中。
- [Value](../../../Calculus/Value.lean) 与 C 的 Prod 判等闭包分别用 String 和 instDecidableEqV，后者由 rfl 核对为 V.dec。V.decs 逐位递归，Ty 派生结构判等。键仍有 LawfulBEq。没有按字段查首值、按桶代判或排序。
- shape 对任意 Program、State、Normal、Label 消去 [execute](../../../Calculus/Machine.lean) 的成功绑定，得到原前缀加唯一末项，无可达性或 accepts 前提。rebuild_eq 用 getLast?_concat 及行等式恢复整个状态。adapt_eq 包含错误及 norm，missCell_eq 覆盖任意所有者和键。request_eq 右侧逐支写出原请求，连票、表和地址整体相等。
- 1.4、1.5 原 [StepTraversal](../../../Protagonist/StepTraversal.lean) 的 search.normalize、edge.execute、children.normalize、follow.execute 四处 ask 都经 request。等值替换不变更首中短路、森林次序、整页计费、追加重查、临查与失败恢复。afterScope、committedScope、resumedScope、onceScope 原命题通过。此处不从逻辑票数推导物理次数。
- 2.1、2.2 专项逐根 #check 和 #print axioms 共 17 项，含判等、行、成功形状、格与请求及四个 Scope 根。传递公理并集为 propext、Classical.choice、Quot.sound。未引入自设公理、占位证明或原生判定绕过。

## 生成物与反例

原脚本 generated 通过。另查 .lake/build/ir/Protagonist/StepReuse.c，request 在 lookup 返回 none 时才计算 x_8=original(x_6)，再令 x_9=adapt(x_6,x_8)。票 x_11 和插入项 x_38 均以 x_9 作答案。missCell 已内联，其另存函数体未被此处再调用。original 的 exec 分支一次 Machine_execute。adapt 对 norm 和错误直接返回，成功时按引用独占情况互斥进入 rebuild。select 只递归一次，whole 为假跳过头比较，全等保留 x_1，未选保留 x_2。无行逆序或长度重扫。rebuild 已选时取末一次，以 x_10 同填事件字段 2 和状态字段 0，各互斥路径只接一次旧日志。行工作随短行长度及实际比较成本增长，另有选中时线性日志成本。

- SuffixCheck 通过双空、单空、异长同尾、遮蔽重名、全等、中间隔断、末异、异名、嵌套空值类型、键类别、集合种类与顺序、重数、同标签且旧 after 异于 now、输入形状错误。
- 在 lean 下以 lake -f protagonist.toml env lean 逐一检查 audit/joint/reuse 下的 StepCheck、TraversalCheck、BucketCheck、Reindex、GrantCheck、SessionCheck、IntakeCheck，退出均为 0。另调用原脚本 native 链接运行 SessionCheck 通过四路、跨批、授权、临查和回滚。protocol 通过联合 19/8 行及各单席 3/2 行，覆盖拒绝后续算、组序和版本。
- 两次分别以 Python subprocess.check_output 将[示例](../example.jsonl)原字节送入同路径隔离 EXE 的新进程，三行均 partial，标准输出逐字节一致，共 2346 字节，SHA256 为 b9c77d6011c7b3f03a7a61d8b0ddf1d27c2cc3552feec0ebf2d33d538c9ead8d。

未改旧脚本的摘要断言。新候选未运行锁定旧摘要的整套脚本。按任务跳过 Projection、依赖它的 InitProtocol 和 36 条基准。[既有长链](bucket-chain/README.md)不能替代新候选独立干净构建、全历史与续行差集、实际地址双射、嵌套请求、调用计数、存活堆与峰值复测。外部授权真实性、中文规则与投影忠实性及全关系接线仍沿用原边界。不承诺节省内存或提速，不签结整体或更新发布入口。
