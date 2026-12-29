# 席位决策第 1、2 组样例复核

主调度按[任务](../../openspec/changes/support-seat-decisions/tasks.md)核对当前样例，供后续离线权限实验使用。正式正向程序摘要以[清单](../../lean/audit/algebra/release.json)的 forward 为准。根目录依次运行以下命令，保留断言。

~~~powershell
python -B -X utf8 decision/audit/replay.py
python -B -X utf8 decision/audit/special/check.py
python -B -X utf8 decision/audit/review/check.py
python -B -X utf8 decision/audit/coverage/index.py
python -B -X utf8 decision/audit/coverage/check.py
python -B -X utf8 decision/audit/window/check.py
~~~

* 1.1 以[时点](timing.md)与[补查](coverage.md)列出模型中的选择、来源、商议、参数和受众。对照 426 份发布源码摘要，77 个非自动分支、37 种角色卡的 46 项友好与 306 个模组键索引复核通过。静态索引不证明每种取值可达。
* 1.2 [手算](boundaries.md)、[普通重放](replay.md)与[特殊终局](special.md)对照了立即结束、继续轮回、最后一搏、WM 及 LL 等已列路径和胜者。原 15 局与另增 15 局分列，变体不能当作独立规则覆盖数。
* 2.1 对[受众与截取](replay-review.md)及[独答窗口](window.md)复跑。新增 15 局共 1370 步的输出逐行符合保存的记录。手下选初区时首轮先有公共阶段行，再有 J 的初区私报，第二轮只有初区，不能假定第一条总是私报。代行 1 和 2 的共同列相同，第 38 步队长结束也须计入选择组。另测 LL 六种抽取各一对正确与错误，共 12 局及 15 对排列比较。第 97 步阶段已公开，控制席仍不公开。第 98 步报告与阶段变化必须整批处理。第 99 步的资格不能回填。
* 2.2 所列样例的跨轮本席记录、轮回重置和正向终点复验通过。扩大样例另测开议、学者、代行和存活或死亡关键人物的希望压制。终局无可选行动。尚未穷尽多选跟随、所有 A/B 锁胜竞争或其他仅有局部证据的分支。

核对结论限第 1、2 组规定的样例与索引。允许以这些样例开展第 3 组离线权限隔离和缓存试验，未证用例保留缺口。遵守[披露边界](disclosure.md)及 [ADR-018](../architecture/decisions/018-seat-decision-visibility.md)。尚未证明所有请求可投递、所有相容制作有共同可交参数、策略或传输的隔离。不接入正式房间、UI、求解器或发布程序。
