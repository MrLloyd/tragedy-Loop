# 第五层分句和实际执行的独立核查

本次只查第五层及第四层对接。程序取 E788，正向取 931c8fd1，完整摘要见[实录](IndependentScope-e788.json)。后续修改守卫须另外确认。核对[原始解空间](../../../../docs/inverse/solution-space.md)、[分句证明](../../../../docs/inverse/propagation-relations.md)与[架构 02、05](../../../../docs/architecture/README.md)。对照侧可读制作和原始标签，生产侧只取授权目标和正在检验的候选分支。

## 从原件反查

依[来源约定](../../../../facts/canonical/source-policy.md)在[事实目录](../../../../facts/data/catalog.json)取全部 FAQ、行动牌、角色及[数学目录](../../../../docs/math/coverage/catalog.md)九个全名对应的规则、身份、事件。逐份按 ID 回读核对原件类别，并与[审查索引](ReviewIndex-e788.json)的来源 ID 双向相减。共 849 项，无差集，既有范围标记为 790 适用、32 部分、27 域外。将 306 个模组父键分别回查[装配条目](../../algebra/module-index.tsv)标题、[实装绑定](../../algebra/binding-index.tsv)父项 ID、计算子项原件路径及[见证](../../algebra/witness-index.tsv)原键。绑定与见证各 2477，原键不重，两向差集为空。按模组回数 345 个计算子项。来源 ID 一致只验证定位。

实参另从[九份首行制作](../../../tests/configs.json)、[27 份逐规则制作](BoundedInputs.jsonl)及本次六份制作反查，三组分别对应[逐边](ReviewEdges-e788.json)、[逐规则和局部代入](BoundedUse-e788.json)的实录部分及[新增实录](IndependentScope-e788.json)。下表每配置按原制作的 y、x、y2，名单明确写出的正反面按本模组标题回查，及日历真事件键去重。不计复制推演、覆面、未请求分支、局部替换盘或其他专项样本。列出已在制作中明示的键数，尚须检查实际触发。

|配置|来源 R/I/E|计算子项|制作记录数|这三组明示 R/I/E|
|---|---|---:|---:|---|
|FS|6/8/7|21|13|3/3/4|
|BTX|12/12/9|34|1|3/2/1|
|BTX+|13/13/11|39|1|3/2/1|
|MZ|12/13/11|45|7|4/5/2|
|MC|12/13/11|41|3|4/4/2|
|HSA|12/13/11|36|6|6/7/2|
|WM|12/13/11|39|2|4/7/2|
|AHR|12/13/11|45|3|7/11/2|
|LL|12/12/11|45|6|5/9/2|
|合计|103/110/93|345|42|39/50/18|

例如 [ReviewPath](ReviewPath.lean) 的 FS 输入只取 R1 与 R5。第 39 步读到 G8.段列的实参为 FS.E5，读取某一公共根不足以证明 R6 发动。[有界输入](BoundedInputs.jsonl)的 11/16-FS-I1、11/16-FS-R6 则在第 33 步实读 G12.声明，逐次索引分别为 331、342，来源分别为职员、FS.R6。MZ 的 07-MZ-1 与 07-MZ-2 第 133 步都实读 MZ.E7，G8.通过分别用教主与临时工，134 步席 2 的末组重数分别为一与二。另两份 02/14-MZ.E3、02/14-MZ.E7 的第 39 步以黑猫为实参，不能据同节点认为走了原事件段列。

## 逐根缺口与补测

在 E788 下执行 `python -B -X utf8 audit/joint/propagation/ReviewE788.py --bounded`，按[审查器](ReviewE788.py)的优先级，487 个域内根中实录效果式 132、合法原串式 19、实录正式式 6、实录节点 96、未全受理 7、局部 21、未触达 206。按实装绑定的根集合求交仍有十个原键完全未触达。

* F2/16.4、16.5、18.4、F8/79.1 及记法与共同证明/9.7 指向 F2.Valid 或 G5.初始身份。前者在 [Casting.parse → validate → diagnose](../../../Rules/Casting.lean) 以未定值 null 进入，后者由 [initialWrites](../../../Rules/DealRestore.lean) 在 [beginGame](../../../Rules/Flow.lean) 的第零点读取。新增六条实录都经此成功初始化。逐边探针只在 step 和 EffectSupport.keep 内计数，不把初始化外推为某个动作的提前调用。原串提前检查见 [RawSupport.reject](../../../Protagonist/RawSupport.lean) 的部分字段验证。制作诊断的非空未定参数不由这些实录证明。
* G8/87.6、87.7 取[真实事件式](../../../Rules/EventEffects.lean)中的谋杀第一段、不安扩散和散播第二段。HSA/154.6、154.7、154.8 取[九取下](../../../Rules/DuskFlow.lean) 506 的 HSA.取下。以下新增实录直接核四个根的实参和读写。其余根不能按这五个绑定的覆盖推断。

### FS 后段选人

从 08/09-FS-住院患者-1 改同日真事件及标题，保留住院患者为当事，逐条由正式正向程序重放前 46 步，再按原始 page 的首行行进 17 步。用 enabled 取未缩完整域，取值见实录 check 的 46、50。

* 不安扩散、散播在 46 步后都能选职员、男学生、医生、住院患者。47 步选职员，51 步两条第二段都以自然数 0 为该轨实参，读 eventPrev，只余男学生、医生、住院患者。第一目标被排除，当事仍可选。47 步写 eventPrev 后到 51 步之前没有覆盖。选男学生后，第 52 步 311 读取 adds 并改变 tokens，四种权限对旧目标都拒绝该步。
* 散播 47 步实写 removes，48 步读取却只改变 used，四权限对旧目标都保留。不安扩散在同一位置改变 tokens，四权限均拒绝旧目标。没有盘差不能反推未消耗。
* 谋杀在 46 步后只余同区另一人医生，47 步以自然数 0 调 G8.谋杀/1，写 deathRequests，48 步实死并拒四个旧目标。不能把“另一人”统一改成排除第一段目标。

### HSA 旧宿主与中断

以[正向旧例](../../isolated.json) cases[10] 的输入重新求原始标签。原制作保留作中断例，另交换班长与女学生的身份作无中断例。第三例用 R4 配 R7、R12，班长梦魇，职员魔女，女学生关键人物，医生平民，首轮以 R12 给都市加诅咒。三例 46 步后附着均为都市、班长。58 步 502 写 oldSites 为都市、班长，当前附着改为职员、班长。

* 无中断例班长实死。梦魇例班长不死。二者均在 61 步 506 以单位真值调用 HSA.取下，读取 oldSites、attached 和 loc，撤下旧宿主处诅咒至学校，保留刚附着的职员。四权限对新目标均留、旧目标均拒。下一步 505 已读取改后的 attached。
* 原制作班长是关键人物，58 步实死，59 步 503 写 demands。62 步 505 后直接到 47，未进入 506，不能跨中断套用取下结论。见实录 check 的 oldSites 和 attached。

## 复核方式及边界

从原入口同版正式对象，用 [BoundedUseTrace.build](BoundedUseTrace.py) 在独立临时目录链接 plain 和 traced。链接前后核对 snapshot，使用 [BoundedUseTrace.actual](BoundedUseTrace.lean) 的正式初态与原始标签，未替换盘面。临时工作目录的 `audit/joint/propagation/BoundedInputs.jsonl` 只放实录 inputs 按序列化的六行，UTF-8、Python json.dumps 默认分隔、ensure_ascii=False、Windows 行尾。manifest 中 probeInput 是这六行的摘要，BoundedInputs.jsonl 是工作树原 27 行的摘要。各执行 `actual` 一次，traced 环境 REVIEWLOG 指向临时文件。两者标准输出逐字相等。编译插桩有 fopen、fprintf 的声明警告。

以 [records](ReviewEdges.py) 还原每步原调用和四席检查。逐项断言各提前序列相同，四种权限的新目标都通过，旧目标在发生授权变化时被拒。按先后及重数核提前读为原步读的子序列。实录 edges 每行依次为一步起算的步序、四权均受理、节点点号、节点下标、模式、原值、实变字段、旧目标拒绝数、正式读和提前读。末两列按零基下标指向 index 中的读字段或调用和实参。六组共 400 步，四权均受理 382 步，其余 18 步只检本地投影。计入全部步有正式读 150249 次、提前读 87822 次、旧目标拒绝 544 次。实录 SHA-256 为 `da0be074ab3f51ffb33fcc7667b430057f5db35def098b499095b3bee04c4b1e`。

该检查固定每一已达父状态和原值，运行[动作](../../../Protagonist/Action.lean)及[效果](../../../Protagonist/EffectSupport.lean)检查，不能从中推出自然调度访问这些原位的批次。完整模式逐行的全称结论另见 [complete_row](../../../Protagonist/IntervalComplete.lean)，须传入真实可达、正式正规形、原标签成员、未访和成功执行。制作前另需 [H/F 原位](../../../Protagonist/FourthModule.lean)及实测，不能以同键最终命中代替。E788 的 H/F 未在制作前读授权组列，独立修订依据见[组序推导](../../../../docs/inverse/joint-receipt-order.md)。只凭本次同根交集和真史样本无法核签 5.1 的全部分句。
