# 8a29e31 正向复验总表

2026-12-30，Windows x64，项目内 Lean 4.19.0。总调度已核对各分支基线和正式文件。未改规则、引擎或验收脚本，未重签。

|证据|实际结论|
|---|---|
|[数学定义](forward-math-8a29e31.md) 504e7f4|F2 混合错误顺序差异已实跑确认，终局后序列注释需限定。未发现推翻所查定理的反例。|
|[证明与入口](forward-lean-8a29e31.md) 94aa6b9|两项内存比较漏检已独立复现。隔离模式下的缺口不等于当前工作区程序异版。9 个定义另验公理。|
|[实装](forward-impl-8a29e31.md) df2a445|额外消息、位置重数的负例可绕过局部断言。未证实真实程序泄露。领地跟随需补可达见证，默认独立复算限 19 局。|

## 本机复现

在仓库根目录把 .tools/lean-4.19.0-windows/bin 的绝对路径加到当前进程 Path。以下均不使用写入验收记录的选项。

1. 在 lean 下运行 python -B -X utf8 audit/algebra/verify.py --strict，通过 43 个声明根、50 项公理核验和变异负测。正式 forward.exe 的 SHA-256 为 931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe。[冻结版检查](baseline_check.py)输出的三项缺证指原冻结版本。
2. 在 lean 下运行 python -B -X utf8 audit/algebra/recalc.py，通过 [ADR-019 的 12 例](recalc.md)。在根目录执行 python -B -X utf8 legacy/verify.py independent，19 局 1824 步逐项通过，38 个盘面及事件篡改被检出。另运行同命令加参数 19 20，两例原生封存为 99、142 步，第一例的四元路径传给只收三个参数的 Transcript 时抛出 TypeError，第二例未进入独立比对。[脚本](independent.py)只预设前 19 局。这两例不计作数学复算通过，也不视作规则错误。
3. [FS 首行](../../tests/FS.jsonl)仅改 seats 为 3，分别对正式 forward.exe 提交 validate、initialize，均报“范围外”。再删除 title，两者均报“缺输入 title”。[F2](../../../docs/math/foundation/config.md)先查范围。差异影响报错顺序，四次均拒绝。
4. 在 lean 下将 import AlgebraMain 及逐个定义的 #print axioms 送入 lake env lean --stdin。main、Rule.Driver.handle、Rule.Driver.serve 依赖 propext、Classical.choice、Quot.sound。Rule.Flow.beginGame、Rule.Machine.step、Rule.Machine.reviewStep 依赖 propext、Quot.sound。Rule.Round.program、extra、policy 不依赖公理。未发现额外公理。清单中这九行空数组并不代表都无依赖。

正式入口与 [ADR-007](../../../docs/architecture/decisions/007-rule-algebra.md) 的依赖方向不变。正确性仍以指定版本、前提及授权域为限。未复验 UI 或部署环境。
