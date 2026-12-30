# 跨构建的逐批历史和续行复核

**两侧 3,419 次请求的回复和所列会话字段逐字节一致。** 复核对象为 [8a29e31 的正式程序](../baseline.md)及 [fc68a9f 的隔离程序](../suffix-check.md)。沿用 [291230 的 36 条实况输入](../suffix-paths/README.md)，涵盖九配置、每种各三份单席及一份明示联合。没有向求解器补充制作秘密、全局状态和幕后标签。

## 程序和观测

[驱动](compare.py)核对源码清单、差量、两侧程序摘要和已有采样记录。对每个已构建目录，用同一份[离线探针](Probe.lean)替代链接响应文件中的 Main 对象，保留其余对象，在临时目录生成独立验收程序。仅调用原 [Joint.request](../../../../Protagonist/Protocol.lean)，没有复制搜索逻辑。各样本各侧独立进程，批次间只沿用各自的 Memory。未更改正式构建、协议或发布入口。链接使用已有对象，需信任对象来自所核源码，程序摘要本身不能证明这一点。

1. 逐个重放同一实况的共同前缀。36 个 open 和 3,203 个 append 或 more 各用 work=1，原始回复摘要另与两侧先前正式进程逐批核对。固定已完成批数，不按本次耗时截断。
2. 每条加五次请求。先送过期版本 1 的 more，再用版本 2 续一批，用版本 2 再次正常追加相同完整观察，用过期版本 2 续算，最后用版本 3 连续工作两项。要求过期时 invalid 且所查记忆逐字段不变。其余都必须 partial。
3. 每批比较完整回复、版本、turn、plan.q、recorded、reason、saved、prior 的 Lean JSON 序列。后两项保留全部原串、候选、当前行和控制栈，以及按原序带标签、消息、受众、后态行和续点的事件。V 与 Ty 使用原有带构造器的编码。保序保重，未按游戏键去重。另断言旧尾保持、优先消费 prior、工作位置计数、查询续行相等、原串解析和日志末项一致。比较在进程外直接按字节做，保存的只有摘要及计数。

## 结果

[逐条记录](results.jsonl)中 size 是每侧该样本的回复及内部字段总字节数。digest 按请求、回复、内部字段的顺序逐批累积 SHA-256，含换行。总计每侧 1,458,514,377 字节。两侧各有新增历史 412 项，按每次新增统计其中 13,084 个事件，回复共 84 个结果项。可含相同历史和跨版本重复，不能当作独立解数。

再次提交时 32 条有旧项，共 168 项，三单位工作消费 64 项，16 条还留 104 项。计入第一次追加的 20 项消费，两次共消费 84 项。两次过期请求共 72 次均保持观测字段。MZ 四条未得到新历史。未比较函数闭包、索引桶布局、工作表、许可票和内部指针。此项只证实这些固定输入和批次的编码一致，不能推出全域等价、实际速度、内存收益或穷尽性。没有启用优化或签结任务。

## 复算

在本树根目录用 Windows x64、Python 3.12 和 PATH 中的 Lean 4.19.0。第一行仅复核留存摘要、来源与计数。第二行完整重跑，两个参数需各自指向保有对应版本 .lake 链接对象的 lean 目录。$stop 为停止标志，$until 为含时区的 ISO 截止时间，$out 使用未占用的结果文件路径。复算后与本目录 results.jsonl 比较。采集程序退出时清理临时文件。

~~~powershell
python -B -X utf8 lean/audit/joint/reuse/suffix-histories/verify.py
python -B -X utf8 lean/audit/joint/reuse/suffix-histories/compare.py --base $baseLean --suffix $suffixLean --stop $stop --until $until --out $out
Get-FileHash -Algorithm SHA256 $out,lean/audit/joint/reuse/suffix-histories/results.jsonl
~~~
