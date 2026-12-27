# 统一表达实施前的基线

2026-12-26，任务 1.1–1.2。以下记录只回答旧候选实际交付了什么。新表达、新程序和证明需重新验收。根目录执行 `python -B lean/audit/algebra/baseline_check.py`，仅校验旧证据与六项交接表。加 `--live` 会逐项与工作区比较，发现任何不同都退出失败。

## 版本和独立性

- [原始复跑输出](recheck.txt)记录 Python 3.12.10、Lean 4.19.0、Lake 5.0.0-6caaee8 和四个退出码。按[原说明](../../../README.md)配置 PATH，设置 `$env:PYTHONUTF8=1`。根目录 `python -B -m verification` 通过 21 个文件，`python -B lean/audit/baseline.py` 通过 36 个输入，`python -B lean/audit/inventory.py` 重读来源得 2636 行，均未刷新原记录。在 lean 目录运行 `python -B audit/gaps.py`、`lake env lean audit/Induction.lean`、`lake env lean audit/Acceptance.lean`。
- [只读原件](locked.zip)保留 189 个文件，[逐文件 SHA-256](version.json)按原路径列出。含数学锁、来源表、原始独立预期 `docs/math/coverage/blind-*.md`、`traces.md`、`comparison.md`、`verification/reference.py` 及其依赖、全部旧 Lean 受审文件和测试。压缩包内各路径仅供核验，禁止从中导入正式程序。复算输入仅来自 `inputs.md`、`verification/inputs.py` 及制作、标签。先运行并封存全部输出，再由进程外的比对端解读预期。复算器使用旧 Python 值类型，旧程序产生的日志只作回归对照。新程序不得生成预期。
- 候选 `lean/.lake/build/bin/forward.exe` 实测 137491968 字节，SHA-256 为 `88165639eb13ca57834af60e37dce03defe6fefa05df0613470033a8fc97cf7b`，与原 `review.json`、`isolated.json`（21 局）、`comparison.json`（19 路 1824 步）一致。此处只保存原程序摘要和受审源码，没有把可执行文件装进测试资料。
- **已知漂移**。原 `timing.json` 的 137491456 字节程序摘要为 `9c7783c415db73dd52f9a24b9aa6c9b15b5227bb6f4554fefb69331bf429febc`，属于 WM 勘误前版本。旧负测、2842 次改选与 7584 步也须另验。12:25 按冻结清单比较工作区，唯一不同为实施期间新增四个库的 `lean/lakefile.toml`，原文件已[先行保留](lean/lakefile.toml)，原摘要 `4ee3dc355567b3dda6b741d8ec802f46328753b7b85f44e51a30550a9bea731e`，新增后为 `610252b1ca31c90eaa921dec594004ca6d9d0337a839c79895160a9ffc6da1c2`。此次复跑使用工作区的原 Proof 和 Model，未将新库接入。冻结件的 64 项受审文件逐项匹配原 `review.json`。

## 数学依据和登记变化

[G6 修订](../../g6-diff.json)与 [WM 修订](../../wm-diff.json) 的流转哈希相接，脚本核对两次均涉及的 flow、math-lock 和 sources 的中间版本以及各最终文件。[裁定索引](../../../../docs/math/coverage/index.md)与[交互审计](../../../../docs/math/coverage/audit.md)区分项目决定与原文。

|键|当前要求|旧候选核对点|
|---|---|---|
|D|前八种配置必给公开开关 0 或 1，LL 禁给|Config.switchOK、validate|
|Q1|普通答题按制作名单，临时工不追加衍生卡|questionKeys 读取 roster，按制作身份展开表里|
|Q2|先尝试杀害，取下时无版图回库存|phaseInstruction 的 detach 读取当时位置|
|Q3|同批同卡直接移动同目的地，所有来源保留|compatible 逐对检验，实际移动与跟随另判|
|G6/45.5、H.禁止密谋/oncePerLoop|普通明置回手，即使无效，同轮可再用|Tables.entry351 限次为 false，recover 按牌区回手。旧 Python 仍按轮限|
|G9/108.2、WM/162.6|阶段 9 其余效果和任意项后按真实 EX≥4 一次请求主死，保护适用。提前结束不补做。轮末独立读 EX，失败且达 4 才失去余轮|optionalInstruction 调用 closeDay，nextDay 推日，branch 另判失败与余轮。旧登记只指向阶段尾，不能据此抵扣轮末验证|

[逐键前后表](ledger.tsv)中，行号指只读包内 `lean/audit/<表名>.tsv`，从 1 起。2636 行中取计算 1460、常量字段 523、常量 364、引用 130，共 2477。其余说明 75、证明 52、类型 23、已核空 9 留在原清单。未找到独立的勘误前 TSV，故依据[历史核验记录](../../results.md)及本次差异逆向还原**登记状态**，前列不代表旧文本或原始文件逐字还原。前后仅 WM/162.6 从分支待核转直接登记。G9/108.2 的条文有改动，登记类别未变。

|时点|直接|字段|特化|细分|登记|待核|其中分支|
|---|---:|---:|---:|---:|---:|---:|---:|
|登记前（还原）|501|505|559|170|1735|742|667|
|登记后（实测）|502|505|559|170|1736|741|666|

两版另有 7 项引注、15 项记号和说明、19 项证明与示例、20 项类型与基础运算、14 项可达性与不变量待核。登记不等于运行见证。

## 归纳反例与原六项

[旧任务](../../../../openspec/changes/make-forward-model-executable/tasks.md)的冻结件有 33/39 项勾选。[交接表](handoff.tsv)逐一保留 7.1、7.2、7.4、7.6、8.3、8.4 的验收依据。新增的有效域完整性、额外归约等价及整场终止另验，不能冲抵任何旧义务。

[Induction.lean](../../Induction.lean) 已重跑，完整证明保留在只读包。对每个合法制作 c，synthetic 设首日志为自动边，实际第一步必须选队长，synthetic_unreachable 由重放排除两例。

1. `inv_not_progress` 令栈仅含 `.action (.place none)`，尚未发牌，满足 Inv 且非终局但无边，报“放置域为空”。需由发牌、回收和放置次序推导每席手牌及可用落点下界。
2. `inv_not_inductive` 令栈仅含 `.action .exitStep`，原 Inv 成立，自动步成功后 active 的栈却为空。需由阶段图、正常返回点及中断返回点推导尾栈合法性。

[Acceptance.lean](../../Acceptance.lean) 退出 0 仍报告以下三个缺名。完整类型取 Forward 命名空间，使用原始单步。

```lean
reachable_inv : ∀ (c : Config) (s : State), Reach c s → Inv s
reachable_progress : ∀ (c : Config) (s : State), Reach c s → outcome s.now = none →
    ∃ l t, step s l = .ok t
reachable_descent : ∀ (c : Config) (s t : State), Reach c s → step s .auto = .ok t →
    autoRank t < autoRank s
```

Reach 的构造仅为合法制作的初态以及实际成功步的闭包。辅助性质 H 必须由构造推导。两个反例否定仅依赖 Inv 的归纳策略，原命题仍未证。生成报错不算空域，运行时秩检查也不能替代下降证明。
