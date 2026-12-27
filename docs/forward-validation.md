# 正向规则引擎本地验收记录

2026-12-25，Windows AMD64，Python 3.12.10。关联 [implement-forward-rule-engine](../openspec/changes/implement-forward-rule-engine/tasks.md) 和 [ADR-003](architecture/decisions/003-forward-kernel.md)。使用仓库提供的数学材料，按[算子对应及保持性](forward-proof.md)核查实现。

## 复跑结果

在根目录执行，均正常退出。标准库项目无单独打包步骤。代码编译检查对 forward、tests、verification 下 50 个 Python 文件逐个调用 compile，不生成缓存。

|操作|实际结果|
|---|---|
|`python -B -m unittest discover -v`|90 项通过，0 失败、0 错误、0 跳过|
|`python -B -m verification`|正式数学基线的 21 个文件均一致|
|`python -B -m verification.structure`|1,606 项对应、130 条转引、874 个程序条件与 60 个控制点通过静态核对|
|`python -B -m verification.branches`|[2,036 个受检执行行](forward-branches.md)均被测试触达，含局部构造与防御分支|
|`python -B -m verification.replay`|[17 条基础路径和 2 个对照](forward-replay.md)共 1,824 步。累计比对 2,147,645 个候选标签，实际执行指定路径。首次差异为空|
|`python -B -m verification.scenarios`|[37 项数学场景、9 项附加代入、22 项引擎场景](forward-scenarios.md)断言通过。故意错误均按预期识别|
|`python -B -m verification.benchmark`|[性能记录](forward-benchmark.md)包含单步、首个后继、全部后继和整场重放。每组另核结果一致|
|`python -B -m unittest tests.test_algebra tests.test_combine`|10 项通过|
|`python -B -m unittest tests.test_paths tests.test_interactions tests.test_modules tests.test_multiday`|21 项通过|
|[使用说明](forward.md)中的两个示例|首次商议直接决战域 36 项，答错判 J 胜。开放 FS 标准路径 131 步，胜者为 0、1、2|
|`.\openspec.cmd validate --all --strict`|3 项通过，0 项失败。仅验证规格格式|

## 解释与复核

复算要求所有输入局执行完毕后才加载预期生成模块。两侧共用数据类型、输入和常量标识。预期方独立列出例局适用的菜单、批次、冻结值、续点、消息和胜者，按相同的程序帧编码展开数学稿省略的自动步。例局中 AHR 的杀人狂强制完成也单列执行边，每局两轮各多一个完成后步骤，最终总数以本页和逐步报告为准。

结构条件清单用于检测审阅版本以后的变化。执行行统计未测量所有布尔子条件的真值组合。对任意合法前缀的依据是[按控制点分类的人工论证](forward-proof.md)，有限回归只覆盖报告所列的代入。程序和复算均由本次实施编写，尚无第三方独立代码审阅。未验证极长历史的内存上界，完整日志保留在进程内。本文不据此推断求解器的全树搜索性能。
