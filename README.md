# 惨剧轮回辅助决策器

独立正向推演的正式入口为 [Lean 正向数学模型](lean/README.md)。[数学层](docs/math/README.md)表达四席九配置的规则，[实装](lean/Rules/Round.lean)将同一份封闭表达交给通用求值器。支持制作校验、合法域、单步、分页、重放、四席观察和有效域查询。见[验收总表](lean/audit/algebra/release.md)、[全称证明与实测边界](lean/audit/algebra/acceptance-reach.md)和[实施记录](lean/audit/algebra/work.md)。

2026-12-29 正向新版已完成[隔离与正式验收](lean/audit/algebra/official-931c8fd1c8.json)。[本次复算](lean/audit/algebra/recalc.md)涵盖选择分组、移动公示、友好与调用时序。联合求解器已按同一正向基准单独复验。

从项目根目录在 PowerShell 启动独立程序。

```powershell
$env:PATH=(Resolve-Path .tools/lean-4.19.0-windows/bin).Path+";"+$env:PATH
$OutputEncoding=[Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding=$OutputEncoding
Set-Location lean
lake build
Get-Content tests/FS.jsonl -Encoding utf8 | .\.lake\build\bin\forward.exe
python -B -X utf8 audit/algebra/verify.py --strict
Set-Location ..
python -B -X utf8 preview/build_status.py
```

## 解空间

[主人公联合求解器](lean/Protagonist/README.md)使用正式 Lean 正向模型。可以仅凭初见查询，也可以在首轮正常复原后到决战入口或直接终局之间，用单席或明示授权的三席完整观察打开查询。用 `append` 提交扩展后的完整历史，用 `more` 继续当前版本。每批返回已核实的游戏键和候选，空片段仍可继续。程序不会读取主持端剧本。

**当前增量求解改动尚未发布。** 见[增量验收](lean/audit/joint/frontier/README.md)。此前的发布记录见[第六步验收](lean/audit/joint/history-verification.md)及[启动复验](lean/audit/joint/verification.md)。启动器会拒绝运行与发布清单摘要不符的程序。在仓库根目录用 PowerShell 试运行[单席示例](lean/audit/joint/example.jsonl)。

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ";" + $env:Path
$OutputEncoding = [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
Push-Location lean
try { lake -f protagonist.toml build protagonist } finally { Pop-Location }
if ($LASTEXITCODE -ne 0) { throw "联合求解构建失败" }
Get-Content -Encoding utf8 lean/audit/joint/example.jsonl | python -B -X utf8 lean/Protagonist/run_protagonist.py
```

[原始定义](docs/inverse/solution-space.md) · [逐历史等价](docs/inverse/joint-history-search.md) · [逐规则复验](lean/audit/joint/rule-verification.md) · [六阶段双向证明](docs/inverse/joint-proof.md) · [定理与实参核验](lean/audit/joint/verification.md) · [独立复算](lean/audit/joint/validation.md) · [发布清单](lean/audit/joint/release.json)。故障时停止求解。

## 本地复验

在根目录运行 `python -B -m unittest discover -q` 检查现行测试台。按[维护说明](test-ui/README.md)构建角色只读查询并验证浏览器。旧 Python 规则包、Pyodide 和 Worker 已从工作目录移除，历史对照只在[临时目录](docs/architecture/legacy.md)运行。

- [事实库](facts/README.md) 保存规则正文和来源。
- [架构说明](docs/architecture/README.md) 采用 arc42。
- [OpenSpec 配置](openspec/config.yaml) 约定规格写法。进行中的提案放在 openspec/changes/，生效规格放在 openspec/specs/，历史变更放在 openspec/changes/archive/。

## 本地工作流

在项目根目录使用 PowerShell。运行 .\openspec.cmd list 查看变更，运行 .\openspec.cmd list --specs 查看生效规格。
在 Codex 中使用 $openspec-propose 提出需求，审阅后用 $openspec-apply-change 实施。运行 .\openspec.cmd validate --all --strict 检查规格格式，另行执行功能测试，验收后用 $openspec-archive-change 归档。

OpenSpec 安装在 .tools/openspec。需要恢复依赖时执行 npm.cmd ci --prefix .tools/openspec。无需 Git。


## 测试 UI

两个入口都使用 [Lean 正式引擎](lean/README.md)。在 Windows x64 安装 Python 3.12。若使用[发布包](惨剧轮回分席房间.zip)，请先完整解压。无需安装 Lean 或连接互联网。

- 单机双击 [启动测试台.cmd](启动测试台.cmd)。浏览器自动打开，默认 FS，可走样例、手动输入、撤回或编辑剧本。刷新重置，关闭启动窗口结束。原 HTML 改为启动提示。
- 多人双击 [启动分席房间.cmd](启动分席房间.cmd)。按[分席说明](preview/分席说明.md)分发个人链接。只在可信私网使用。

[维护与验收](test-ui/README.md) · [接入决策](docs/architecture/decisions/008-lean-test-ui.md) · [数学证明索引](lean/audit/algebra/proofs.md)
