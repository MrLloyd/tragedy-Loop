# 第四层在联合入口的六组实例

适用 [ADR-017](../architecture/decisions/017-joint-protagonist-solving.md) 确定的单一入口。以[第四层清单](joint-pruning-checklist.md)和[原始解空间](solution-space.md)为准。这里区分三种命题，分别是原史在指定位置有支持，实际程序访问了该位置，以及持续供给工作时最终访问。无论另一来源何时补回，都不能推出某位置有支持。

## 实例

固定同一版本、当前受众、当前目标 K 和原串 w。给定原史 r 的任一个切分 x·l·y。取正式解析 j、初态 b、依次重放 x、l、y 的 s、t、u。没有前后步的停点由空重放处理。分支条件若还固定牌、日、角色槽、来源、覆盖席或某个写法，就在这个证人上同时固定，不允许分别换一条合法历史。

|第四层|由原史到当前层|能推出的排除与期限|
|---|---|---|
|观察|从 u 的整列全等取 s 和 t 的全部授权列前缀。由 l 的正式整体转移得消息及盘差。见 [Fourth.from_step](../../lean/Protagonist/Fourth.lean) 的 before、after、effect 和 [EntrySources.Issued.first](../../lean/Protagonist/EntrySources.lean)。|原组串不可拆换。只在当前 K 上排该步及后继。追加重新对列，未授权席不成为观测。|
|必要域|取 l 在实际 normalize 中的原行和执行结果。Action 与 Effect 两次检查读取同一 s、同一控制和 l.values。制作传输只在授权给非 J 且正式解码相同的原位比较，见[传输](../../lean/Protagonist/CastTransfer.lean)。|只能排当前激活分支的不相容取值。未定来源取并，不能提前固定，也不保证每个保留值命中。|
|关系支持|同一制作原地址解码后按原槽取值。所有观察列在同一盘上选择同一来源轴。逐表的读出、写回和同时支持用 [all_rows](../../lean/Protagonist/ModuleOriginsLocal.lean)、[all_asked](../../lean/Protagonist/ModuleForget.lean) 分开检验。|漏行必须先补表。仅凭有共同赋值的条件定理还不能说明已从正向取得该赋值。实际来源义务逐项核。|
|数量与容量|从 [located_address 与 capacity](../../lean/Protagonist/Fourth.lean) 的重数占用取 Matching.Valid，反证任意严格容量割与已算否定，原始结构经 [at_panel](../../lean/Protagonist/FourthReady.lean) 反查到 Make.loadSlots。|只覆盖这个原地址原图中的真实占用。建图之前的规则过滤另据[增密核查](propagation-fs-review.md)。其他时段的耗用和新增量不能并入同一缺额。|
|来源与可达范围|后缀 y 是 t 的完结证人，故任意 k 的反向投影包含 t。未访 l 同时在实际行动行和 remaining 中。控制、写入和消息必须来自一次 execute。见 [split_iff](../../lean/Protagonist/Fourth.lean)。|无相容后继才能排该前缀。存在相容后继不保证终局，可分别取立即停点和继续步。静默边也有原标签。|
|覆盖与冲突推广|从父分支取原地址和原标签，按当前页、恢复页、优先串、生成或暂缓拆分。逆向用同一解析和真实转移还原。见 [Ready](../../lean/Protagonist/FourthReady.lean)、[stop_iff 与 ticket](../../lean/Protagonist/EntryPartition.lean)。|历史冲突跨目标必须另证全部假设继续成立。past_exclusion 只搬运原串初见等不变字段，原目标的后继排除不继承。|

## 对接到请求和回报

任意请求行列经 feed 得到的会话满足 Ready。临查从 Session.start 和 installGrant 重新取得 Ready，若用旧会话则经 resume 接续。对非冲突会话的任意批内前缀 n，advance_ok 给出实际中间会话、原计划不变、存储的根和整史分割有效。故 Ready.inside 可在第 n+1 次工作上应用。结束、拒绝和回滚的内存仍按 [ScheduleProtocol](../../lean/Protagonist/ScheduleProtocol.lean) 的请求分类。不能对一个未实际消费的工作位置断言本批已有输出。

若有优先串则按表首取票，否则按 [next_slot](../../lean/Protagonist/FourthSelection.lean) 确定恢复页或当前页。原文格直接得票。制作格必须先证同址选择保留，再按[受限压缩写法](propagation-schedule.md#受限压缩写法的读值桥)搬运解码，不能假定两次 Json 的树形相等。对拾得的同一 w 和每个 r，已命中或未决且精确的同史停点合起来当且仅当 OriginalHistory。逆取时从 AtStop 取最后控制点，按重放唯一性还原事件列，接上同一初态。空史同样成立。已访集合只把原标签移入其真子树。对外按键去重在这一等式之后，首次报告的键与保存的全部史分别由 [EntryCoverage](../../lean/Protagonist/EntryCoverage.lean) 核对。

六组共用的反例与程序定位见[独立复审](../../lean/audit/joint/propagation/ReviewFourth.md)。该清单核对第四层对接的适用范围，不代签尚未核实的各配置实参。

## 从全允计划到当前票

固定一份实际受理的制作计划 p、一层自然数 c 和该层的 JSON j。这里的全允是对既有计划的结构名单解除槽许可，保留原附参、真实日历、重数、例外、延迟名单和来源写法。不能把它理解成任意文字的集合。

1. 对原地址先用同一成功初态、标签史及命中取 [permitted](../../lean/Protagonist/SlotPriorPermit.lean)。旧计划只在新目标逐列延长时用 permitted_earlier。固定语义占用，按卡名与等名内的次序复原。把原日历、附参与显省来源随卡一起搬到许可域。反向忘掉许可，用同一搬运得到全允地址。由此 [plan_address](../../lean/Protagonist/FourthPermit.lean) 的双向式在同一 c 和同一个 j 上成立。下标未必相同。若整份计划是冲突空表，全允计划亦无地址。
2. 对许可后的每个实际下标，拆成面板、解码和读点。[Reading.tables](../../lean/Protagonist/FourthModule.lean) 在同一初态和同一重放上分别取身份、放置、LL 字母、轮初、轮末和事件的行。公告准入和伪造看实际公告行，区域效果看重复区间的各个左盘和请求重数，主死与失败的出现条件分开。FS 从同一见证取整轮的资源路径。于是 all_origin 同时给出九配置的两个方向。正向用实际选中还原地址，逆向从已经有原史的同址制作为每张表提供见证。没有要求调用方再证一遍筛选器返回真。
3. [scheduled_next](../../lean/Protagonist/FourthPosition.lean) 在恢复页按优先串长度加页序号取工作量，在普通页按积压量加时钟差取工作量。H 地址要求层零，F 地址用三角数反对角线；若所有层共用一族，按 shared_layer 把值搬回原层。故 [plan_dispatch](../../lean/Protagonist/FourthDispatch.lean) 从原制作给出本版实际工作位置、真实拾票和同一串。不存在从原文枚举绕回制作地址的步骤。
4. 对压缩回读，[Wire.ordered](../../lean/Protagonist/ModuleJsonProof.lean) 按工具链对象栈序重插键，数组不换序。深度五已经覆盖顶层、名单、卡、来源列、来源对。由 [OnPage.encoded](../../lean/Protagonist/ModuleJsonTransfer.lean) 知原树和重插树均读出同一行。源码对应见[读值桥](propagation-schedule.md#受限压缩写法的读值桥)，其中对象字段顺序正是 fold 中的新项插在表头，解析器按遇见顺序插入。仅在这个受限生成域由该引理取得重插树。实际原史还直接给出解析成功。若不调用源码引理，Ready.actual_page 的另支会给出具体不等的读键，不能隐去该支。任意已拾取的原串则由 Ready.picked_history 无条件还原，适用于优先、H、F 和 U。

以上语义地址和读值分别覆盖第四层的必要域、关系支持及容量。观察与来源的逐步落点不经过制作树传输，直接对 w 和 r 用 split_iff。换版推广只继承原位和已算正向结果，all_origin 读的是当前授权与目标。对任何成功原串，含完全不在全允计划内的写法，全局实际输出用 EntryCoverage.actual 从请求给出逐历史双向式，独立于制作树传输。

## 首批与旧页

[版本起点](../../lean/Protagonist/FourthOpening.lean)取正常 open 或 append 真正交给 run 的会话 s。首批支付 m 得到 t，之后正额度续算的前 i 批支付总数记为 D(i)。某张票在零起算位置 n 上工作，由 m+D(n+1) ≥ n+1，把总工作分为 n、1、剩余三段。按 advance 的加法式拆分，第二段就是该票的 one，末段抵达续算实际状态。若 n<m，票在首批已经处理，不要求 t 仍有整版待办。若 n≥m，落在后续某批。Opening.dispatch 从全允计划用 InPlan.readback 消去解码等值前提，标准库的受限传输按[逐支复核](../../lean/audit/joint/propagation/ReviewJson.md)单列。

前缀传递先对齐席序，再分别传递消息和组的前缀关系，见[前缀证明](../../lean/Protagonist/FourthAncestry.lean)。由[受理归纳](../../lean/Protagonist/EntrySources.lean)，新建无旧项，当前新暂缓取自反关系，恢复票再暂缓沿用来源，追加只把旧来源的前缀关系与本次延长复合。故 previous_plan 可在多次追加后对任意仍在队列中的旧来源应用 earlier_address。它证明旧计划内仍有这个制作值，没有把旧下标当作新计划的下标，也没有把旧筛选结论延用到新目标。

### 指定旧页的逐史等式

固定追加前的暂缓项或未完复查页 p，连同其来源版本、计划及原 turn。固定原位的值 j 和新目标 K，取 w = j.compress。许可前的全允地址先拆交错、非空面板及分支，由 decode_address 直接得到五层片段和重插读值等式。这里尚无选票，无须假设已过许可。许可后的指定页则从 OnPage 独立取得同样两条性质。

对 H/F，resume_old 把 p 原样送入恢复列。若该列第 i 项为 p，工作序号精确为优先列长加 i，由扣账后的 drop 得表头 p。即使同值出现多次也逐个 i 成立。对任意 (w,r) 属于原始解空间的见证，按前述受限源码对应取重读对象。当前计划在到达这一工作前不变，故在此处用同一 r 取得全部关系支持和真实交付。反向由 Delivered 的逐史等式，实际保存树中的每个相容停点或未决相容补全都还原到同一 w 的原史。再按首批分解式接到实际续算。若单独只用内核而漏票，必在该页给出重读树与重插树不同且成功行逐键有差的证据。原文页直接取原串，不用片段。以上仅合成现有定理，原地址、算法和计费均不变。
