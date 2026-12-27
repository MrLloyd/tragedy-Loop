# 模组核对

按 [modules.md](../../docs/math/forward/modules.md) 的式号查阅。表中 R、I、E 号均带左栏作用域。命名常量和能力分支的实际声明可在 [bindings.tsv](bindings.tsv) 和 [instances.tsv](instances.tsv) 查找。各模组共用 [Loop](../Proof/Loop.lean) 的轮末保持、续轮上界、轮末和快照进展引理，[Preserve](../Proof/Preserve.lean) 的提交保持，以及 [Progress](../Proof/Progress.lean) 的非终局指令非空引理。这些引理不证明任意可达帧均能生成有效指令。局部盘面只用来激活指定分支，不主张制作完整或从初态可达。

|配置与来源|计算定义|动态核对|
|---|---|---|
|FS 13，R1–6|fails、slots、contributions、ordinary、useAbility|[Classic](../tests/Classic.lean) 的 held 核对主谋初区和学校、三种 Y 各配三 X、暴徒 0 至 2、选版图加密后轮限。双 X 由 Boundaries、Counterexamples 拒绝。Rules.fs_single_x 证明有效配置只有一个 X|
|FS 17–24，I1–8|ordinary、openingRequests、loopEnd、deathsTogether、traits、forcedKiller、cultChoices|held 核对主谋、传谣、杀手、暴徒特性、邪教选择、杀人狂各自持有者、关键人物与亲友同死。Modules 核对亲友历史和下一轮加友|
|FS 30–36，E1–7|segments、effectInstruction、eventPart、hospital|Classic.effectCases 从效果帧经 successors、step 到来源尾，逐编号检查分段加减、同批事故、失踪实际位置、自杀、邻人和远距。另有 Boundaries.emergency 核对发生与调用|
|BTX 43，R1–12|castOK、fails、slots、openingRequests、currentRole、ordinary|Classic.btxCases 核对少女、四个末条件、五个仅槽来源、前轮增量和杀人狂常驻。R11 走 held 的版图加密。Rules.btx_prev_none 验证无前轮时授牌|
|BTX 47–52，I1–12|skills、deathsTogether、counters、ordinary、forcedKiller 等|held 重跑继承项。btxCases 核对不安定因子的两种能力、两种相恋死亡方向、时间旅者禁友例外和不死、最终日失败、求爱者主死。魔女仅参与初区及表定特性|
|BTX 56，E1–9|eventPart、segments、fails、Core.occurred|effectCases 检查九项效果、蝴蝶效应 3 倍邻域和神社上限，btxCases 区分有无真实发生。独处共式另用 audit/check.py 变换持有者和邻居数量|
|BTX+ 60–70，R1–13、I1–13、E1–11|Config.base、originalRole、grants、correct、eventPart、hit 与 BTX 共式|重跑 held、btxCases、effectCases，核对末轮偶数双授、希望的友好判定和控制席、绝望控制席。Modules 检查先复制后转换、前轮活死、两种正确答案。Rules.plus_common_answer 和删除转换负测约束入口|

三种配置的开关两端均由 [Compare](../tests/Compare.py) 逐步核对，BTX 另有首答错误结尾。每条路径包含完整日志、控制方、原主和受众，详见 [results](results.md)。

## 第二组模组和共同入口

[Dispatch](../tests/Dispatch.lean) 逐一运行全部九配置的 103 个规则、110 个身份和 93 个事件。[输出](module-witnesses.txt)中 slots 表示该条规则单独选入的槽数，options 表示无额外实物、仅有一张活卡时在第 5 和第 9 阶段查询出的任意能力数。0 是该盘面上的数量，不代表该条款没有能力。身份逐条比较当前名和特性，事件逐条经真实发生判定、合法后继、提交、完成与现象判断，到达步骤尾，输出列为边数。对运行中的每条自动边另验下降量。该文件按 ID 记录入口执行，未宣称每个布尔条件都取到了两个值。

|配置与来源行|额外检查点和证据|
|---|---|
|MZ 77–94，R1–12、I1–13、E1–11|mzCheck 通过 openingForced 验证 R1 与 R11 前轮目标及同批亲友加友，currentRole 覆盖与移除，忍者公开选项、揭示史、预言家和强迫症优先级，魔术师死亡清除。Modules 和 Compare 对照 E3 真实键、假名、无现象及 AI 公开名调用，eventWitness 另测初区密足时的主死。局部引理 mz_overlay|
|MC 98–122，R1–12、I1–13、E1–11|mcCheck 覆盖前轮槽阈值、双胞胎虚拟位置与死亡落点、投毒者和黑猫替代。eventWitness 比较 11 个事件实际增量、时限和封锁。Segments.homicide 从槽 0 与 2 开始，杀关键人物时检查截断，杀平民时检查完成后愚者清除。局部引理 mc_hunt_interrupt|
|HSA 126–156，R1–12、I1–13、E1–11|hsaCheck 区分真尸与密尸、丧尸数量、纸老虎、胆小鬼和鬼魂同批、地缚无目标、附身死亡后另边撤下。Segments.curse 核对远方、护卫、两枚及截断，Prefix 检查三日双当事人和 Q3 的 81 个后继，Modules 核对群众。局部引理 hsa_detach_ids、hsa_remote|
|WM 160–178，R1–12、I1–13、E1–11|wmCheck 运行深潜者、巫师、目击者、下降后槽史与 R11 替换，Modules.wm 区分同盘异史首发、无现象、余轮和胜利优先，Boundaries 两开关耗尽，Compare 重选与资格，Actions 旧印。局部引理 wm_skip|
|AHR 182–220，R1–12、I1–13、E1–11|ahrCheck 核对 R10、R12、叙述者授牌、布道者死时后续与末条件。Modules.ahr 覆盖 0、1、2 次移动，Boundaries.worldCompletion 覆盖爱丽丝、提线木偶和童谣并发，Compare 检查表里成对逐题的域与答案。局部引理 ahr_pair|
|LL 224 起，R1–12、I1–12、E1–11|llCheck 覆盖版图密修正、背叛和抑制、怪杰、次日密钥、网络名流和空日历推理。Modules.letters、Boundaries.sixth 验证个人锁胜和终局。Engine 检查全部分配，Compare 核对 C 两个回答的全域、声明、判定、资格公开时点及胜者。局部引理 ll_lock_stable|

阶段入口、控制方与具体计算文件见 [phases](phases.md)。逐项绑定进度由 audit/check.py 另行统计。本页的条款索引不替代未完成的唯一绑定或全域证明。
