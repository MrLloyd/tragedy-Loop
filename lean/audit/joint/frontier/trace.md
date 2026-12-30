# 增量求解的实际调用与故障试验

对应[任务 3.2、3.3](../../../../openspec/changes/implement-joint-incremental-frontier/tasks.md)、[架构 02、05、09](../../../../docs/architecture/README.md)和[反例审查](../../../../docs/inverse/joint-frontier-counterexamples.md)，只核对已返回的有限批次。[逐历史证明](../../../../docs/inverse/joint-frontier.md)和[切点矩阵](cuts.md)另行核对。这里的零次专指已完成的搜索未被重新求值，追加仍要读旧状态、比对列、选择切点，可能首次探索很长的旧段。

## 方法

[驱动](trace.py)读取本次候选程序的链接响应文件，保留正式 request，在临时目录复制六份生成的 C，插桩后重新链接。以[验收入口](Trace.lean)接收完全相同的请求，逐条比较插桩与原程序的原始回复字节。只在独立进程中记录，正向和求解器源码不导入验收。核对测量前后全部链接对象、响应文件和程序的摘要，另存六份生成代码、测试文件、各请求链和回复的 SHA-256。摘要只用于复算，调用身份在内存中使用完整相等判定。

|现场|判据|
|---|---|
|Init.compute、Flow.beginGame|按完整原串统计求初始判定与开局。核对开局收到的 JSON 确由当前原串解析得出，包括初见不合者。解析失败可无开局。|
|StepReuse.original、Machine.normalize、Machine.execute|拿实际 State、Normal、原始标签核对调用实参。历史身份为原串及完整日志标签序列，执行边再加末标签。忽略版本、深度和来源，从打开即累计，批内重复也计入。逐批按时间顺序与新增未命中票据比对，核对提交表容量。|
|Session.pick、Session.visit|从旧会话的游标与待续原串数独立计算本次每一项该从哪里领工作。先消耗有限优先项，然后每项推进一个全域地址。核对每次领取和批末游标。记录串访问数减实际初始化数为根表读取，票据数减真正求值数为单步表读取。|
|FrontierCut.choose|对真实输入逐事件累加所有授权列和非空组，包含空前缀。与逐版最近同一整步比较。包含未决叶排序和命中历史定位两种调用，未抵达旧点时允许空值。|
|批末保存的状态|以实际根和逐边日志重建所有已生成前缀。核对已保留的节点均真实生成且不重复，非根数量与成功边相等。初见不合的根可仅有初始化记录。|

[九模组样本](../reuse/suffix-paths/paths.json)各取 0、1、2 单席和明示三席。每条链依次为打开至复原发牌（2 项）、连续追加到①入口及②入口（各 1 项）、续算（2 项）、相同目标追加（1 项）、续算（2 项）。旧列到新列之间只有公开盘面，无新增选择组。另由[专项驱动](trace_gain.py)只取 [FS 样本](../fixtures/same.json)各授权列，④结束打开，学校密谋增加后追加至⑤结束，再续算，三批各一项。求解器不接收样本的主持制作、标签或切点。

## 实测

[九配置记录](trace.json)与[学校密谋记录](trace_gain.json)按链逐批列出，以下只合计打开后的工作。首次在旧前缀求值指操作未见、父状态在先前请求已经生成，是首次正规化或新边的子集。读表不包含遍历已保存状态的普通读取。

|组别|批数|根重算|已求前缀再正规化|旧边重放|全域重置|首次初始判定|首次开局|首次正规化|首次执行边|首次在旧前缀求值|根表读取|单步表读取|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|九配置 append|108|0|0|0|0|36|4|196|208|72|72|0|
|九配置 more|72|0|0|0|0|60|24|254|342|0|84|0|
|FS ④→⑤ append|4|0|0|0|0|0|0|72|104|16|4|0|
|FS ④→⑤ more|4|0|0|0|0|4|4|340|452|0|0|0|

- 合计 40 条链，含打开共 228 批，回复逐字节一致，均为 partial。所有初始判定也没有重复。开局少于初始判定，因为通用地址可能给出无法解析或制作不合法的原串。追加后旧前缀上首次求值 88 次，说明保留未决工作确有实际作用。正常样本中单步表读取为零，已完成部分直接留在前缀树，未再次请求单步。
- 追加及续算共核对 952 次切点计算，其中 192 次有共同位置，其余候选在其当前日志中未同时满足任何旧点。实际选点与逐事件累加相符。LL、MC、MZ 三模组的 12 条短链未出现共同位置，本测量仅覆盖它们的地址推进和实访判定，不能据此推断无解。
- 学校密谋增加时，四种授权各自先有一键，追加第一批零键，随后 more 再得一键。每次追加从已存根首次执行 26 条边，再次续算新访一个原串。初始批未看到的分支仍能贡献结果。这一例没有假设密谋增加只可能来自主谋。
- 两套验收使用同一链接对象清单、同一批生成代码及同一个程序，程序 SHA-256 为 `0c704d97332421cb42aca0530224346667a3beefcd641023ac3881f460ff9744`。九配置首次采样期间构建对象发生变化，锁校验拒绝了那轮。本表使用末轮构建固定副本重跑结果。

## 故障试验

在九配置 FS 联合链首两批上，逐次新开隔离进程，只注入一个故障。四次均保留原样的两批回复，四次均未通过轨迹检查。逐项结果见[记录](trace.json)的 mutations。

|注入位置与故障|验收拒绝原因|
|---|---|
|追加完额外调用一次真实 execute 重放已算边，丢弃结果|旧边重复 1 次，且实际调用序列超出票据|
|追加前将全域游标清零|实际领取或批末地址不符|
|追加前删掉一个有兄弟、尚未正规化的未决节点|批末节点缺失|
|让选择切点的函数一律返回未知|2 次遗漏实际共同整步|

## 复算

在仓库根目录的 PowerShell 使用 Python 3.12 和 Lean 4.19.0 Windows 工具链，确保 lean、lake、leanc 在 PATH 中。先在 lean 目录构建，再运行两份脚本。可用 `--root` 指定另一份同版本独立构建的 lean 目录，`--out` 指向尚不存在的结果文件。默认仅打印摘要。

~~~powershell
Push-Location lean
try {
  lake -f protagonist.toml build protagonist
  if ($LASTEXITCODE -ne 0) { throw "构建失败" }
  python -B -X utf8 audit/joint/frontier/trace.py
  if ($LASTEXITCODE -ne 0) { throw "调用核对失败" }
  python -B -X utf8 audit/joint/frontier/trace_gain.py
  if ($LASTEXITCODE -ne 0) { throw "学校密谋核对失败" }
} finally { Pop-Location }
~~~

探针依赖当版 Lean C 导出、参数顺序与链接响应文件。换工具链或变更函数签名后须重新核对插桩。验收专用的外部函数 repeat_old_edge 在临时 Machine.c 中定义，只在故障注入时调用，正式程序和证明均不引用。只核验成功提交的正常请求链。未在这里计入临查、失败回滚及跨会话重开。测量值不外推无界穷尽或性能上限。

## 中止检查

正式[启动脚本](../../../Protagonist/run_protagonist.py)直接运行可执行文件，不设限时。[启动测试](../test_launcher_time.py)检查调用参数。在求解器目录中检出的 maxHeartbeats 只约束 Lean 编译。两份外部验收脚本对单个被测进程设 180 秒上限，超时终止整次测量，记录只在全套检查完成后创建。

本次另从仓库根目录将外部等待缩为零，真实进程触发 TimeoutExpired 后检查到脚本以“外部测量截止，本轮中止，未验收”退出，未生成验收记录。这次中止未计入上表。

~~~powershell
@'
from pathlib import Path
from unittest.mock import patch
import subprocess, runpy
launch = subprocess.run
observed = []
def cutoff(cmd, *args, **kwargs):
    if Path(cmd[0]).name == "protagonist.exe" and "input" in kwargs:
        observed.append(kwargs["timeout"])
        kwargs["timeout"] = 0
    return launch(cmd, *args, **kwargs)
with patch.object(subprocess, "run", cutoff):
    try:
        runpy.run_path("lean/audit/joint/frontier/trace.py", run_name="__main__")
    except SystemExit as exc:
        if not observed or not isinstance(exc.__cause__, subprocess.TimeoutExpired):
            raise
        print(exc.code, observed)
    else:
        raise RuntimeError("中止后意外通过")
'@ |python -B -X utf8 -
~~~
