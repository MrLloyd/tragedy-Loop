"""逐个冻结键登记验收入口。分句范围显写，禁止遗漏、重合或把新键自动归入旧证据。"""
import re
from link_flow import links

# 同组只共享同一测试入口和场景。函数名以源代码实际拼写为准。
locations = {
    "F": "audit/algebra/review_flow.py",
    "R": "audit/algebra/ReviewFlow.lean",
    "C": "audit/algebra/ReviewCards.lean",
    "S": "audit/algebra/ReviewScenarios.lean",
    "s": "audit/algebra/review_scenarios.py",
    "M": "audit/algebra/ReviewModules.lean",
    "m": "audit/algebra/review_modules.py",
    "a": "audit/algebra/review_abilities.py",
    "e": "audit/algebra/review_event_rows.py",
    "W": "audit/algebra/death_wm.py",
    "T": "tests/CastingCases.py",
    "L": "Calculus/Laws.lean",
    "I": "Rules/ReachableInvariant.lean",
    "X": "Rules/Fixed.lean",
    "B": "audit/algebra/bindings.py",
}

scenes = """
F2
16.1-5 18.1-3|局部代入|Casting#matrix T#fixtures|九配置正常输入、缺值、范围外、零日轮、越域副线与未定诊断均在制作点检查
18.4|定理|X#config_at_reach|任意原始可达前缀保持制作表各键
19.1-3 19.5-7 20.1|局部代入|T#fixtures T#check|FS.R5 的零至二人、BTX 截顶和来源袋反排、MC 与 AHR 省略歧义来源拒绝
19.4|局部代入|F#constraints T#fixtures|AHR.R6 空面填平民、漏背拒绝，R4 和 R7 检查成对次序
20.2-6|局部代入|T#fixtures F#constraints F#casting|LL 已有密钥与另给杀手，局外人原配、平民、因果残片排除与复制局外人
21.1-5|局部代入|T#fixtures F#constraints F#casting F#ahr|双胞胎、侦探、祭品、愚者、怪杰、强迫症、AI、妹妹及成对豁免
21.6-7|合法历史|F#appearance T#fixtures|临时工主谋，开轮本体平民，衍生卡保留主谋，禁止直接制作临时工？
21.8-11 25.1 26.1 29.1 30.1|局部代入|F#constraints T#fixtures|双少女、爱丽丝、关键人物、复制忍者、真假自杀及复制成对豁免
27.1|局部代入|F#casting|HSA.R5 与 R7 不可混用，男女、两性、无性、复制槽均代入
28.1|局部代入|T#fixtures|情报商、漏替换、选择另一主线、替换自身
32.1-5|局部代入|T#fixtures F#constraints Finale#run|BTX+ 空平民集与漏选、错选，复制前后单点转换，答题双解
33.1-3|局部代入|T#fixtures F#appearance|手下初区、神灵轮、转校生日、仙人限度与领地区域越界
33.4 36.2|合法历史|FinaleRound#draw s#setup|首队长三选、LL 首轮六个排列和 AAB 拒绝，抽取前截回
34.1-4|局部代入|T#fixtures|重复日期、重复当事人、连续杀人两日、HSA 群众和误配、同名事件越域
34.5-6|局部代入|T#fixtures S#events|FS 拒假名，MZ 伪造事件以自杀公告，AI 调用按公开名
34.7|局部代入|Events#permuteSources|临时工原定一行产生本体、衍生卡两轨及各自邻域
36.1|定理|Rules/Installed.lean#starts X#initial_full|成功制作等价于可初始化，初态各字段覆盖
36.3|合法历史|s#setup|九配置逐席初见和三种队长边
F9
43.1-5 47.1 48.1 49.1 50.1 51.1 52.1 53.1 54.1 55.1|局部代入|Casting#matrix s#setup X#decision_switch|每模组 d 省略、空值、0、1、2，合法分支逐席初见及任意可达前缀开关不变
F3
9.1-4 10.1 11.1|合法历史|F#appearance F#immediate|开局、两日两轮、提前结束的保留队长、候场转实位、复原回初位和身份重装
11.2 12.1|合法历史|F#duel a#chorus|盘上实枚与禁行解除、死亡、复活和决战清盘
13.1-3|局部代入|F#check S#moves DeathFlow#wm W#check|次元转换及世界移动、槽上升、军人保护与决战归零
13.4 17.1|局部代入|Friendly#exZones FinaleRound#draw|非字母清回库存，LL 双射按席发放并截回
14.1-3|局部代入|Deal#effects C#single C#gifts|牌区键和回收，旧希望保持除外且再授编号二
15.1 21.1-3|定理|L#record_project L#record_past Rules/PrefixLaws.lean#from_log audit/algebra/ReviewPrefix.lean#exact_cut|追加记录后各席投影连接，旧前缀不变，按实际日志可截回与重演
15.2 18.2-3|合法历史|F#appearance F#last_day F#duel|失败后快照留旧盘，密钥任务日轮边界、复原清要求、决战清活动修正
16.1-3|局部代入|Friendly#domainCase Friendly#exZones Rules/EventSourceHistory.lean#reachable_used|阶段、共享轮限、御神木日限与实际来源登记无重
16.4|局部代入|S#moves S#events m#silver|世界移动零至两次取出现位，灭绝之火首发与再发，AI 调用无发生记录
16.5|合法历史|F#appearance F#check|角色登场、衍生与轮末原槽来源区分
17.2|定理|R#qualifications R#stable|商议或分流在先，资格不再改写
17.3|定理|R#question_bound R#totals|制作角色分面给题键，已答过滤且余题数有界
18.1|定理|Rules/FinaleRound.lean#round_prefix|全前缀控制带，实际程序以明确地址保留续点
19.1|局部代入|S#lockAndJoint Friendly#lock|LL.B 第六次沟通即时锁，先有希望则压制
19.2-3|定理|L#terminal R#stable|终局无可行边且资格末步不变
F4
28.1 28.5-6|定理|L#edge_iff L#exclusive L#reach_replay|真实合法边与正规形匹配，模式唯一，前缀可重放
28.2 28.4 31.1 32.1|定理|L#record_project L#record_past audit/algebra/ReviewPrefix.lean#silent audit/algebra/ReviewPrefix.lean#exact_cut|消息按受众投影，无该席受众则观察不变，截回各席观察精确
28.3 34.1-5 34.10|合法历史|F#hidden s#hidden F#ex_relay|十二种暗置顺序不改变主人公观察，翻开后区分，截回恢复，附着不含序号
30.1 34.11|合法历史|s#setup s#hidden F#appearance audit/algebra/ReviewPrefix.lean#first audit/algebra/ReviewPrefix.lean#private_config|逐席初见秘密仅 J 可取，商议权和 talk 零、一分支
34.6-9|合法历史|F#check F#hidden FinaleRound#draw FinaleRound#ordinary|J 幕后、私有暗面、字母分配、共同作答与公开判定按席核对
36.1-2|局部代入|Deal#matrix C#gifts|九配置手牌与授予消息数，多来源只发一次
36.3-5|局部代入|C#marks S#publicDeaths W#check F#last_day audit/algebra/ReviewFailure.lean#reachable|医院事故主死与角色死亡同批公示，关键人物死时另步登记失败，轮末未补报。任意提交的失败与死亡请求不可同发
36.6|合法历史|F#last_day F#immediate|末日任务和无失败立即结束的分流
38.1 38.4-5|局部代入|F#ex_relay Friendly#exZones DeathFlow#possession FinaleRound#draw|新增两张同位、选人转一张、保留库存下标、旧位解绑及字母隔离
38.2-3|局部代入|C#twins Events#permuteSources Events#maxStages F#ex_relay|两轨伪装自杀交换所在表仍原卡先于衍生卡，教主各段分别处理，附着次序不构成选择
F7
58.1-6 60.1|局部代入|Basis#main Algebra#tests|九数两两组合、闭区间与空集、集合积及映射，显式零与域外分开
60.2-3|局部代入|EventsResources#run Algebra#tests|袋保重，同格原量一至三枚和超额扣减
60.4|局部代入|SpaceDomain#main SpaceProgress#Domain.power|有限积和零次幂有唯一空元组，空集正次幂为空
60.5|局部代入|T#fixtures|FS.R5 无上限的暴徒两张保留，BTX 传谣人另按表上限截顶
60.6-7 69.1|定理|L#replay_add L#replay_reach L#reach_replay|对空列和逐步延长归纳，任意有限合法前缀可显式重放
64.1 65.1|局部代入|T#check s#setup|九配置实例、槽表、候选域、制作身份及公开字段
66.1 68.1|定理|I#legal_prefix I#reachable_inv L#terminal|成功制作后的每个前缀满足状态约束，终局不可延长
67.1|定理|L#record_project L#record_past audit/algebra/ReviewPrefix.lean#exact_cut|观察连接与截回等式
71.1-3 71.5-6|局部代入|Algebra#tests B#modules_negative Calculus/Check.lean#check_sound|拒绝悬空、同名和互调，删 G10.区域后沿实际调用定位缺口
71.4|定理|Rules/Reachability.lean#reachable_descent Space/CostExpand.lean#expand_exact|实际自动步严格降秩，补步与逐步一致
71.7|构造|Algebra#tests|纯归纳示例。赋秩 2n 加当前为 b 的示性量，b 到 a 降一，a 的正数分支到较小输入 b 亦降一，零返回。无游戏分支
F8
76.1-12 78.1|定理|I#reachable_H I#reachable_inv audit/algebra/Invariant.lean#fromStart|任意原始历史同时给出字段类型、位置、库存、牌区、字母、控制、轮日与前缀
79.1|定理|I#legal_prefix Rules/Installed.lean#starts Rules/PrefixLaws.lean#launch|成功制作给出唯一初态和所有后续前缀
80.1 81.1 82.1 84.8|定理|L#reach_replay L#replay_reach L#replay_add Rules/PrefixLaws.lean#from_log audit/algebra/ReviewPrefix.lean#same_trace|零步、接边、可达与实际日志重演双向，完整标签列确定后续
84.1-7|定理|L#accepts_iff L#edge_iff L#deterministic Rules/Reachability.lean#reachable_modes Rules/PrefixLaws.lean#domain|正规形菜单、可行输入及后继精确，非终局可推进
G1
7.1|构造|audit/algebra/source_values.py#source_map|证据取值次序属于冻结事实库的字段来源约定，运行只读取已核常量值
7.2|局部代入|Casting#matrix Adjudication#main Deal#movement|D 开关、Q1 制作卡、Q2 取下去向及 Q3 同异地相容
7.3-4 12.1 13.1 14.1 15.1 16.1|局部代入|s#setup S#endings S#events C#single|配置候选、所选规则与角色条件、调用或真实发生、明置牌逐层取读
11.1|合法历史|s#setup|输入单本特殊文字拒绝，空特殊文字的九配置可开局
18.1-3|局部代入|Deal#movement Events#permuteSources EventsResources#run|同卡同地可合并、异地不可选，双轨参数及库存袋保重
18.4-8|局部代入|Priority#main Friendly#refusals S#negative|六层优先、同层冲突与明示例外的三种排列，正式节点歧义及空域拒绝
G2
25.1-4 25.6|局部代入|Events#permuteSources Friendly#grants M#curse|同区排自身，领地与实位并取，未登场有初区，仙人事件视作
25.5|局部代入|Friendly#instanceTest Friendly#effectOK|友好逐卡验移除与死亡分列
27.1-4|局部代入|C#single C#joint DeathArea#sceneTest Friendly#grants|医院三方向和异或、仙人虚位相邻与远方无顺时针目标
27.5-7 29.1 30.1 32.5-6 34.1|局部代入|Deal#movement|禁行、免禁、起点封锁、仙人、从者多保护对象和实移
32.1-4|局部代入|Deal#movement Events#permuteSources Events#maxStages|同卡同地合并，异地拒绝，双轨 81 个相容赋值及六段分开选参
34.2|局部代入|F#appearance Friendly#effectOK|复原清盘与单卡移除分查
36.1-3 38.1|局部代入|Friendly#grants M#plot S#countTest|实物总量、友和希、不安和绝、密加绝减希截零及零扣减
40.1-3|局部代入|M#plot Friendly#exZones C#gifts Rules/ReachableInvariant.lean#reachable_stock|同位附着、库存和实物分型，实体范围、护上限、版图容量
40.4-9|局部代入|Friendly#grants Friendly#edges Friendly#refusals a#both_tree|无视、傀儡、绝望与希望、拒绝和特殊例外
40.10|局部代入|DeathArea#sceneTest|目标不死或从者不死时的请求及护结果
G3
47.1-7 49.1 50.1|局部代入|EventsResources#run EventsResources#exercise audit/algebra/ReviewTransfer.lean#generated audit/algebra/ReviewTransfer.lean#transfers|一至三枚不安与零至两心理医生的先扣后转，交换来源，撤余额检查命中负测，五提交实际表先扣后转
47.8-9|定理|audit/algebra/ReviewTransfer.lean#reachable audit/algebra/ReviewTransfer.lean#transfers Finite/StockTransferLaw.lean#any_order|真实可达的五提交按重数至多一个同时增减的分量，只能同种一枚，任意声明另行提交
50.2|局部代入|Friendly#instanceTest Friendly#exZones EventsResources#exercise|护卫实际转移和冻结护不足，只有原格扣除才可转入
51.1|局部代入|S#moves Friendly#refusals|同日移动出现位与真实槽，WM 29 到 32 的登记和选择上界
53.1-4|局部代入|EventsResources#exercise Deal#movement Algebra#tests|选择保留、原请求保重、实量截断，同键互异位置及重复写拒绝
53.5|局部代入|DeathFlow#wm DeathArea#sceneTest|军人保护下仍结算角色死亡，日末只挡主死
53.6-7|局部代入|S#reselect a#chorus Friendly#instanceTest|仙人原域与移动后补选、复活加友再入死亡检查
55.1-5|局部代入|Deal#movement|保护目标在场、多个实际去向和移动后禁行
55.6 57.1-3 59.1 60.1 61.1 62.1 65.1-2 65.5|局部代入|DeathArea#sceneTest S#events|医院医生、大小姐、从者同批，原格护、不死和替死，实际两死且护只扣一次
63.1|局部代入|C#marks DeathFlow#mc M#plot S#events|死亡并入 LL 标志，旧标志重叠保一份，死时身份、死后目标和失败要求分步检查
65.3 65.6|局部代入|Events#permuteSources Events#bothOrders DeathArea#sceneTest|医院事故逆序重放，逐席逐截回比较，公告只含结果
G4
70.1-6 74.1 75.1|定理|L#edge_iff L#record_project Rules/FinaleRound.lean#round_prefix|节点命中、选择、更新和消息成为实际边，前缀控制带无悬空帧
76.1-3|局部代入|S#lockAndJoint M#piper Friendly#edges|双控制方私报、可放弃项、空目标与后段
77.1|合法历史|FinaleRound#draw|六种双射及伪造重复字母拒绝
78.1 79.1-2|局部代入|Events#permuteSources Events#maxStages DeathFlow#mc|相容参数一次提交，续段、中断和完成分流
80.1-2|局部代入|EventsResources#run S#events|先扣后转与同时死亡替代，避免半盘求值
81.1-2 82.1-3|局部代入|DeathFlow#mc DeathFlow#mandatory Friendly#lock|提交后锁胜、关键人物失败与深潜者死时揭示先于返回
83.1-2|合法历史|F#last_day|密钥末日到期、次日限牌及轮复原清除
84.1-4 88.3 88.7-8|局部代入|DeathFlow#mc Events#maxStages Events#permuteSources Rules/EventSourceHistory.lean#reachable_used|多轨逐段、末段与中断分开，真实使用来源号无重复
85.1-3|定理|L#record_project L#record_past|每席只取可见消息，截回不变
86.1-3 88.4-5|局部代入|S#lockAndJoint Friendly#lock DeathFlow#mc F#immediate|锁胜先于声明，内部触发后回尾，提前结束跳过未入阶段
88.1-2|局部代入|Friendly#grants S#moves M#plot|世界和身份、希绝与有效量按新盘重取
88.6|合法历史|W#check a#branches|连续拒绝后未登记完成，重放与各席截回
88.9-10|局部代入|Friendly#delegate Events#maxStages a#chorus|妹妹调医生、AI 调两段、教主六段只记同一真实发生
G5
7.1-3|合法历史|s#setup|九配置逐席观察与首队长三条边
7.4 9.1 10.1 12.1-5 14.1-2|合法历史|F#appearance|手下两轮重选，黑猫与学者同批，转校生首日、临时工衍生、神灵第二轮
7.5|合法历史|FinaleRound#draw F#last_day|LL 首轮六排列，第二轮沿用
7.6-8|合法历史|s#setup s#votes s#hidden F#appearance F#last_day|商议开启和关闭，talk 两值与资格筛席
12.6-7|局部代入|M#friend S#opening F#appearance|复原后在场亲友与历史交集、跨轮判定和上一轮快照
14.3-4|局部代入|C#sense F#appearance W#check|WM 槽零一四及次日，队长选择或放弃，非队长拒绝，首日登场完成转放置
G6
21.1-6 25.1 26.1|局部代入|C#single C#gifts Deal#matrix|两方 21 个牌种及轮限，含同名不同主、同主两张不安、两类增补
28.1-5 28.7-8|局部代入|C#gifts Deal#effects F#appearance|授牌析取与同种新号，旧除外保留，次轮基础编号复用
28.6|局部代入|C#gifts Deal#matrix F#check|九组发牌及授予条数，多来源同发精确四份公告及四份私有手牌
32.1 33.1 34.1 35.1 36.1|局部代入|C#gifts S#opening e#expected Deal#effects|三项超越世界线四轮、因果残片、叙述者及遗言待授牌后清理
38.1-5|局部代入|Deal#effects C#joint s#setup|单希全体除外、多希回手、绝望不受禁密与范围外配置拒绝
40.1-3|局部代入|C#targets C#twins Deal#place F#ex_relay|四席排幻想，J 排狼人和预言家，H 禁置依当前附着，后来附着也排除
40.4-5|合法历史|F#last_day SpaceDeal#route s#hidden R#place|密钥一张和恢复三张、连续两日四次放置、全局非空
40.6-7|合法历史|F#hidden s#hidden|位置公开而暗面配对只有原主知晓，翻开后四席均能区分
40.8-9 43.1-2|局部代入|C#special Deal#effects C#joint|幻想附加版图作用袋随实区变化，双旅者只免自身禁友，版图不收希望
42.1-6|局部代入|C#single C#joint Deal#movement|方向异或和重复方向、禁移、MZ 禁友、跟随
43.3-6|局部代入|C#special Deal#effects|两邪教徒放弃与实区领地选择积、非空子集，WM 槽 2 和 3，多希按友结算
44.1-7|局部代入|C#single C#joint Deal#oneDay Deal#effects|逐牌加扣、禁止、实量与两张不安重数，版图过滤
45.1-5|局部代入|C#single Deal#effects Deal#consecutive|轮限、除外、回手、同号复用
45.6|局部代入|Friendly#instanceTest Friendly#firstArgs Friendly#edges|班长按自己已用实例回手，没有已用牌时无首段
G9
96.1-2 100.1 101.1 102.1 103.1 104.1 105.1 106.1 107.1|合法历史|F#appearance SpaceDeal#route F#check|两日牌区、轮初及交替，七阶段有无预定路线，跨轮后复原
108.1-2|局部代入|C#marks DeathFlow#mandatory DeathFlow#possession S#moves W#check|LL.A 四五人阈值、诅咒与世界移动前置、同批死亡、九任意后 WM 判定
110.1-2|局部代入|DeathFlow#wm Friendly#lock F#immediate|军人护主、锁胜优先和不补做阶段
110.3-4|局部代入|S#endings F#check F#immediate F#appearance|逐条轮末依据正反、AHR 省写来源、立即结束独立、存盘后分流
112.1-6 114.1 115.1 121.3|合法历史|F#duel F#last_day|神社手下与历史保留、清临时修正、LL 资格先锁及 C 两种结局
116.1 117.1 119.1 121.8-10|定理|R#question_bound R#totals R#entrances Adjudication#main|制作分面计数、非空上下界、临时工只按原卡计
118.1 121.1-2|局部代入|Finale#run Finale#ahrTests|BTX+ 双解和 AHR 十个独立面
121.4|定理|R#skip_exact Finale#fsTests|余题空时即时授胜，非空时不授胜
121.5-7|合法历史|FinaleRound#ordinary F#last_day Rules/Reachability.lean#shrinking_questions|首答 36 种、错答终结、全答正确、重复键拒绝与实际余题下降
G11
130.1-3|局部代入|Friendly#lock S#lockAndJoint S#route|已锁优先结束，未锁按普通轮末分流
130.4-6|合法历史|s#votes FinaleRound#ordinary|商议关闭只有自动步，打开时共同二选一
130.7-8 132.1 133.1 135.1-2 137.1-5|局部代入|S#route F#immediate W#check|32 组普通与 WM 余轮零一、槽三四五、开关及失败边界
135.3-4|合法历史|F#last_day Finale#llTests|LL 续轮保留字母，最后失败先行 C，整组后普通答题
135.5-6 137.6-7|定理|R#entrances R#qualifications R#skip_exact|商议或分流锁资格，答题与判定前驱封闭，余题空不返回
G12
108.1-5 110.1-2|局部代入|Events#sweep Events#maxStages Friendly#domainCase|目录阶段键、卡及能力号，实际发生和调用分列，六段重新取参
110.3-4|局部代入|s#solitary DeathFlow#mandatory|BTX+、BTX、FS 三作用域各取同区一二三人，实际强制入口同检
110.5-6|局部代入|Friendly#grants S#moves|表里、童谣、爱丽丝、提线木偶及额外授权
111.1-4|局部代入|Deal#effects Events#permuteSources e#expected|单选、非空子集、逐目标函数、无参和分支标签
111.5-8|局部代入|M#piper Friendly#edges S#reselect F#ex_relay|空目标强制、缺首项、后段复活补选、转附或放弃
112.1-3|局部代入|Events#permuteSources EventsResources#run S#lockAndJoint|相容积、冻结余额和两代理逐座私有投影
112.4-6|局部代入|Deal#movement S#reselect Friendly#refusals a#branches|多跟随、补选、普通拒绝二选与必拒绝自动步
113.1-2|局部代入|M#curse M#piper M#plot DeathFlow#mc|初区与在场例外、尸体专式、死前身份与死后效果
113.3-4 113.6|局部代入|M#curse DeathArea#sceneTest Deal#movement|远方不算版图，视作与实体分列，方向相邻及执行禁行
113.5|局部代入|S#moves Friendly#grants Finale#ahrTests|表里身份及世界切换先于附加能力判定
114.1-2|局部代入|EventsResources#exercise DeathArea#sceneTest S#reselect Friendly#scholar|同批加扣、库存和清零、护与死亡、复活
114.3-4|合法历史|F#appearance F#duel F#ex_relay|移动、实体和牌区按键覆盖，解除禁行到期清空，库存位置保留
114.5|局部代入|M#ninja|忍者可报制作表中另一身份，实际揭示与身份分开
114.6-7|合法历史|F#last_day F#check|最后日密钥和跨轮改限，逐步核对四席消息
115.1|局部代入|M#curse M#piper W#check|轮初附身和日末任意入口，执行或结束的后续
115.2|局部代入|C#special Deal#effects|两邪教徒 3×2 个逐项选择，放弃或同区禁密非空子集
115.3|局部代入|C#sense W#check S#route|WM 日初至多一次，轮末奖励一次，进入快照再分流
115.4|局部代入|Friendly#domainCase Friendly#exZones|逐项阈值和共享次数，御神木当日用后禁用及次日恢复
115.5 116.1|局部代入|DeathFlow#mc Events#maxStages Friendly#refusals M#piper|末段和中断完成点区分，拒绝不记，空内项与余段
116.2-3|定理|Rules/FinaleRound.lean#round_prefix L#terminal Rules/Reachability.lean#reachable_modes|实际图明确续点不丢栈，非终局持续有后继，终局不返回
"""


def location(token):
    path, name = token.split("#")
    if path in locations:
        path = locations[path]
    elif "/" not in path:
        path = f"tests/{path}.lean"
    return path + "#" + name


def witnesses(req):
    target = links(req)
    out = {}

    def put(key, kind, files, scene):
        if key not in target or key in out:
            raise ValueError(f"越界或重复见证 {key}")
        out[key] = kind, " ".join(location(x) for x in files.split()), scene

    for line in scenes.strip().splitlines():
        if "|" not in line:
            chapter = line
            continue
        indexes, kind, files, scene = line.split("|")
        for index in indexes.split():
            row, span = index.split(".")
            parts = list(map(int, span.split("-")))
            for i in range(parts[0], parts[-1] + 1):
                put(f"{chapter}/{row}.{i}", kind, files, scene)
    for k in target:
        if re.match(r"^[JH]\.", k):
            put(k, "局部代入", "C#single C#joint Deal#effects Friendly#grants",
                f"{k.split('/')[0]} 按持有方检查暗明、移动、加扣、回收，合并时再检禁止、希绝与特性")
    if out.keys() != target.keys():
        raise ValueError("未登记见证 " + str(sorted(target.keys() - out.keys())))
    return out
