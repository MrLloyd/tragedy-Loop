# 后缀候选的逐请求与逐历史隔离审计

范围限[去重任务](../../../../../openspec/changes/deduplicate-joint-rule-search/tasks.md) 3.3、3.4、4.1 的分项复验。**保持禁用。** 依[架构](../../../../../docs/architecture/README.md)第 02、05、09 节与 ADR-002、005–009、017–019，验收单向依赖唯一联合求解器及正式正向模型。没有写入生产逻辑、正向定义、提案、旧证据或发布清单。

## 复跑

Windows x64，PATH 中 Lean 4.19.0（6caaee842e94）、Lake、leanc 和 Python 3.12。在根目录用 PowerShell 执行。构建已保留时可在根目录直接运行第二行。

~~~powershell
$env:LEAN_NUM_THREADS='2'; $env:TMP=$env:TEMP=(Resolve-Path lean/.lake).Path; Push-Location lean; try { lake -f protagonist.toml build Protagonist.Projection protagonist } finally { Pop-Location }
python -B -X utf8 lean/audit/joint/reuse/suffix-chain/check.py
~~~

[新脚本](check.py)先核对[旧脚本](../bucket-chain/check.py)、[旧输出](../bucket-chain/results.txt)、[桥接证明](../bucket-chain/Bridge.lean)与专项文件。原 sources 只接受分桶程序，故另由 lock.json 与 edge-bench 的 CHANGES 重建旧锁，核对汇总后只替换一个期望摘要，再双向核对五目录全部 446 份 Lean 源及 protagonist.toml。旧脚本的 generated、protocol、native 和 certificates 原样调用。没有运行旧版程序。下表为 SHA256，源码汇总按相对路径到摘要的字典以 Python 默认 JSON 排序编码。

|对象|分桶|后缀|
|---|---|---|
|源码和配置|2df20f2038e72148504395684fa05c5a36dad6228823050a81e0f2ab4064adf1|e50ee2c212f882374357da1069a23c44556962a6871fbab7ba511513849ff623|
|StepReuse.lean|7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1|20528eb481449981d671651847f0881271998fd89b30712e39028536c2d899d4|
|protagonist.exe|8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7|c8def8d5b8defac6180a5eefdc5bb33ca1629d263e091f6724bf5586f7720f23|

[正式清单](../../release.json)仍为 7c9b2169…。[后缀核签](../../../../../docs/inverse/joint-reuse-row-suffix-signoff.md)本树文件摘要 9fd44a97cd6797029232b92263c09b71f4ebb9f3af60408c8967febd5e49161a。独立验收未访问树外 Git 元数据。主调度另行核对 e532eba 是 0947f82 的祖先，该核签文件两提交间没有差异，上述摘要与两者相符。另核[原核签](../../../../../docs/inverse/joint-reuse-signoff.md)、[分桶核签](../../../../../docs/inverse/joint-reuse-buckets-signoff.md)、[推导](../../../../../docs/inverse/joint-reuse-row-suffix.md)与[复审](../../../../../docs/inverse/joint-reuse-row-suffix-review.md)。

## 首差搜索与补证

[原定义](../../../../../docs/inverse/solution-space.md)固定九种四席配置、初见零步或正常首盘复原发布后至首次决战入口或直接终局。合法有限 Unicode 原串与有限成功整步标签列同时解释同一授权初见、消息和组序，含自动、秘密、重复、静默与中途停点。单席只取本人，三席须明示许可。只读核对 [Q400](../../../../../facts/data/faq/bd92ec86ba1479f6.json)，其同时事件不授予观察权，选择组依 ADR-019。合法性和发布由正向决定，后缀只读假设路径已有值，无新规则读点或外部信息。未发现核签限定域内的值差异。

|试图推翻的结论|实际分支与排除理由|
|---|---|
|异长也能取尾|[select](../../../../Protagonist/StepReuse.lean) 同步剥头，单边空上传 none。[a] 与 [b,a] 虽同尾仍不选。mismatch 双向排除异长。双空 whole 真、used 假。|
|相等头能越过差位|[a,b,c] 对 [a,d,c] 只取 c。子段 whole 假时本头不判等。longest 给最小切点 d，[uniqueCut](Proof.lean) 用两个 least 互代证唯一。等长 N 下 k=N−d，used 当且仅当 d<N。全同非空取旧整行，末异取新整行，否则新 take d 接旧 drop d。value 忘来源得新行，不能反推地址。|
|同名、同桶足够|重复 x 首项相同而末项不同，k=0。[V.dec](../../../../Calculus/Value.lean) 逐构造检查自然数、布尔、键类别与文字、pair 两侧、many 种类和元素 Ty 及 V.decs 有序重数、null 的 Ty、just 内值。Ty 递归判等。集合换序、空列表异类、深层空值异型均不能共享。|
|旧日志可从 now 推回|[execute](../../../../Calculus/Machine.lean) 绑定、补丁、出口筛选及唯一性、转移、发布解码失败均不能进入 record。shape 对任意程序与类型正确实参推出旧日志接单项，左消去唯一，不要求 accepts 或可达。即使旧末 after 异于 now 且标签重复，也只替换新末 after，保留消息、next、pc 和全部过去。rebuild_eq 代入行等式，取末失败臂在成功前提下不可达。|
|任意结果均能适配|adapt_eq 仅针对 original。norm 含终点、exec 错误含文本均原返。任意伪造成功值无 shape 保证。missCell_eq 用证明无关，request_eq 覆盖整个票和后继试算。|
|碰撞或重复会少交一票|完整键保留操作、原串、now、pc、全日志，exec 加完整 Normal 和 Label。同桶异早期 after 或异模式仍分开。afterScope 仅沿真等式输运，异键保持。committedScope 用同键格唯一处理重叠，resumedScope 逐键恢复。重复请求仍各头插一票。|

[新增证明](Proof.lean) 对任意 Scope 的 Calls 直接数 newest 中指定键的未中票。balance 证明末计数加初始存在位等于初计数加末存在位。空链恒等，单步按键同异和命中拆分，串接消去中间项。无该键调用时逐步由 afterScope 保持存在位。requested 在任意前后调用之间指定一次该键请求，用存在位单调性推出初缺恰增一、初有增零，允许已有票。由 SessionCheck 的 batches_link 可将同计划成功批链拆回 Calls。失败撤回、临查丢弃、另开计划不在此计数中。

## 从生成物检查求值

[Main](../../../../Protagonist/Main.lean) 的 _lean_main 调 serve，循环经 request、handle 的闭包到 installGrant 和 Session.run。run 的 lambda 1 进 advance、one、workItem。priorItem 直达 full，其他经 visit、Init.fetch、dispatch、rooted 到 hint/full。五份 C 的 UTF-8 换行规范化摘要与断言见[记录](results.txt)。生成物位置为 lean/.lake/build/ir/Protagonist。

- [遍历](../../../../Protagonist/StepTraversal.lean) 的 prompt、trees 各一次正规化 ask，各自 lambda 2 执行 ask。生成 C 仍构造原规格回调 x_38、x_61，first 和 allRows 只 apply 第五参 x_40、x_64。前者回调先于递归且首中即停，后者先递归右尾再访问本行，返回按原序。证明字段擦除，不能凭出现旧闭包名认定重跑。
- lookup 先取字段 1，两个操作分支均只在缺项时跳 block_65 取字段 0。request 的 x_7 为 none 才令 x_8=original(x_6)，x_9=adapt(x_6,x_8)。票 x_11、插入节点 x_38 共用 x_9，命中票 x_97 取 x_95。missCell 内联，独立函数体不在此路径。original 互斥进入正式 normalize 或 execute 一次。
- adapt 的两个 tag 0 立即返回。成功臂按引用独占性二选一调用 rebuild。select 仅一次递归，异长返回，whole 的 x_14 或 x_65 为假跳过头判等。三个 Prod 判等点互斥，闭包为 String 和 instDecidableEqV，[SuffixCheck](../SuffixCheck.lean) 用 rfl 核对 V.dec。无逆序或逐层求长。选中后一次 getLast，事件与状态变量对 (16,2)、(26,2)、(36,40) 三条互斥路径各接一次旧日志，字段 2 和 0 同填 x_10。以上为本次生成 C 的控制流核对，未测运行次数、地址存活或收益。

## 从真实协议到历史

1. [协议](../../../../Protagonist/Protocol.lean)从空记忆逐行执行。[受理](../../../../Protagonist/Input.lean)先核正额度、字段、联合 true 与显式 0/1/2 顺序，单席只收一列。组向量须等宽、非全零且列和等于回执数，总数至多一才可省略。单席投影可使同时、先后和反序相同，联合仍须保留组内零及组间顺序。installGrant 重取授权和席序，accepted、start_query、install_ok 与 Prefix 的 runnable、joint 把真实运行与许可关联。外部声明真伪不由程序认证。
2. open 从空表起，more 只接原版本整份 trial。append 核计划和 recorded 的受众、各初见、席序、消息与组前缀。一步可从 9 条到 11 条而无法切出 10 条，故旧 saved 仅优先，新计划清空表、计时和输出，从原域补查。auto 在追加基底、无冲突且 logOnly 时只改 recorded。临查归还旧记忆，重试与后来正式计划可同号。版本错误、域外或 failed_keeps 均保留请求前记忆。旧 delta 有 x、第一项新增 y、第二项失败时应保留 x 撤回 y，直接 discard 或逐项提交都不符合。冲突版无 saved，不推进，依赖公开初见单值和 LL 非空受理列的首轮字母唯一双射及不重抽前提。
3. [调度](../../../../Protagonist/Schedule.lean)先消费 A 的 prior，根用 consumed。队空后 P/F/U 依绝对 turn 模 3 轮转，空页也计一项。令 m 为最长列长，b(c)=4m+16+c。P 取 initial[turn/3] 深 b(0)，A 从旧状态深 b(0) 续行，F 取对角 (c,i) 的 layer c 第 i 项深 b(c)。共享族须 noHermit 的整族等式，turn=4 仍多一步。U 再解 c 为长度和深度，以 i 编原串。P/P、F/F、U/U、A/A 保留不同根和预算。P/F、P/U、P/A 不传首中截断，F/U 不替代原写法，F/A 不合并余深，U/A 不消费对方格。只在同计划同完整键处共用纯步。
4. first 以 (i,i,i) 访问左前缀，先错后中仍失败，先中后错不访尾。allRows 以 (i,右尾长,i) 先右后左，错误取或，结果左接右。成功才下探，执行槽 0、递归槽 1，正规化站点独立。原域重复标签可右未中左命中且两次交付。快速列已去重时不能反推原槽。distinctSlot 证明同父同站点不同下标分离。按深度逐帧剥回至来源和绝对根可定位实际已访位置，依赖同一计划连续成功、根序单调、每节点各站点至多一次。repeatAddress 给任意 Calls 连续两次同址的最短反例。票不能恢复空洞、无票叶或短路未访段，仍需原树和调度。未得整条真实地址双射机器证明。
5. Init.fetch 按原串取 Trace，坏串或无根为空，初始化错误上送。visit_eq、priorItem_eq、workItem_eq、one_eq 逐层连到 batch，run_strip 与 run_forget 分别擦表和族共享。InitProtocol 在 handle、request 和压缩回复上核对投影。Grant.goodPrefix 从空记忆归纳，经 goodHandle 得正常 Covered 或阻断且 saved 空。transfer 仅迁移 Anchored，故 blocked 追加时旧锚定真空成立。未把内部任意 Scope 当作真实授权。
6. [可达性](../../../../Protagonist/HistoryProof.lean)从 Start 的合法初始化和 Reach 构成 GameReach。终局无子，其他点用 reachable_modes、reachable_progress 及合法行逐步延续，forest_total 不能套到伪造控制栈。batch_ok 要求旧项全部 Anchored。P 只需首中可靠，F/A 用 forest_sound。快速完备另需 PlacementLaw 与可达性，反向只用 U 的 forest_complete。对长度 L、编码 i、深 d 取 J(x,y)=tri(x+y)+y，格 k=J(J(L,d),i)。writing_surj 与两次 fair 还原原串和深度。授权列与组只追加，真前缀均过 fits。深零仍验本点，全等正深仍查静默尾。由 universal_iff 和 pending_iff，saved 与剩余 U 真完成之并正好覆盖 ValidHit。
7. [公平性](../../../../Protagonist/Fairness.lean)的 advance_ok 保持覆盖与旧 saved 后缀，advance_add 和 run_steps 合成分批。固定正常计划初有 r 个旧项，累计 r+3(k+1) 个成功工作项足够，actualEventual 给正额度下界。无限失败、换版或机器耗尽无保证。[投影](../../../../Protagonist/Projection.lean)从空日志及每步一项经 restore_path 恢复标签。actualHistory 由 activeCovered 和 per_history 双向连接原串与整史，允许已有命中的零步见证。key_union_iff 再取存在投影。report_iff 仅针对成功正常 run，批内首次新键、partial、complete=false，wire 去秘密文本，外层另加边界或临查标记。不能从键还原唯一历史。

## 核验结果及限制

- 原目录只有 forward.exe，全新双线程构建 360/360 成功。完整脚本退出 0。[证据](results.txt) SHA256 为 690976abab45ef33cc498956b8f0a167c8aa5f7d3bda2502a551605eb732b7f0。旧 141 根类型及传递公理与旧记录逐字一致。后缀 17 根含重叠的四个 Scope 根，合计 154 个不同声明。末段 9 根含四条新证明、Key 判等、Cut.mk，另用 pp.proofs 展开 get?_insert、missCell_eq、request_eq 的三个省略处。全记录去重 160 根，传递公理并集仅 propext、Classical.choice、Quot.sound。
- 逐文件复跑 InitProtocol、GrantCheck、BucketCheck、Reindex、IntakeCheck、SessionCheck，再合入 Bridge。StepCheck、TraversalCheck、SuffixCheck 通过。原生 SessionCheck 用本次链接响应文件去 Main 重链，验证 P/F 分批合批、A 编号、U 空串及手送 visit、临查与第二项失败回滚。合成错误不保证自然可达。
- 协议联合 19 行对 8 行，三个单席各 3 行对 2 行，核录制、临查同号、组序、冲突、空批和版本。另以 9 行对 3 行检查缺许可、缺席号、错宽、错列和、more 夹带字段和域外后连续续算，按换行规范化后的答复字符串比对。
- **仍缺**九配置全关系和读者队列接线、所有嵌套请求与真实调度地址双射的统一证明、跨定位自适应全链证明、九配置四授权全部历史和续行的独立差集。固定流的 Reindex 不能替代后两项。中文规则、LL 冲突及剧本判同到投影的忠实性未重证。内核、编译器、运行库与 I/O 仍属信任边界。按分工未跑基准、动态次数或堆探针。不得据此签结整项或启用。
