# 迁移基线

当前正式验收见 [algebra/release.md](algebra/release.md)，在 lean 目录运行 `python -B -X utf8 audit/algebra/verify.py --strict`。下文保留旧候选的审阅方法和当时未结的差项，须在[冻结件](algebra/baseline/README.md)中复现。

2026-12-25 在根目录运行 `python -B -m verification`，21 个文件与 math-lock.json 一致。旧结构核对 1606 项、130 条转引、1155 子句。另用 `python -B lean/audit/baseline.py` 逐文件核对 [SHA-256 版本表](sources.json)，新增、缺失或改动需先复核差异，不自动刷新。

|资料|用途与边界|
|---|---|
|formalize-forward-rules、implement-forward-rule-engine 两份活动 spec.md|前者限定四席九配置的闭合语义，后者要求可枚举、可复算、可隔离观察。均保留全部合法前缀要求。|
|docs/math/foundation、forward、coverage/{catalog,sources,index,audit} 及来源政策|人工核对与离线常量提取。按字段 wiki、lloyd、ricardo 依次取值。D 指定八个公开开关与 LL 专属，Q1 取制作名单，Q2 在取下段无版图回库存，Q3 同批同卡同地，均是项目裁定。|
|coverage/inputs.md、verification/inputs.py|只向被测进程给完整制作和按路径取到的标签。输入方不可读取预期。|
|coverage/blind-*.md、traces.md、comparison.md、verification/reference.py|独立预期。在全部路径运行并保存结果后才由比对端读取。旧 reference 共享旧值类型，不能充当 Lean 规则库。|
|docs/forward-validation.md 及其配套报告、verification/clauses.tsv|旧版验收与定位依据。旧版的 19 局 1824 步、覆盖与人工论证不计入新证明。|

正式运行程序不得读取上述任一文件。来源审阅、编译和运行验收分开记录。

## 期望清单

在根目录执行 `python -B lean/audit/inventory.py BTX+.I9`。省略键核对全表，也可给出带字段的完整键、来源路径或被引式号。[requirements.tsv](requirements.tsv) 六列依次为键、类别、位置、内容、引用目标或字段、实参或文件摘要。来源路径相对根目录，数学位置相对 docs/math。子句键为节号/行号.句号，常量以配置和条目号区分，实体与牌用 K、J、H 区分。计算行和原字段可能描述同一条件，绑定审阅需消除同义重复。原文有条件分段时应继续细化，行数不代表已覆盖的执行分支数。

脚本复用已锁的来源读取器，核对条款表引用、目录 ID、版本、角色能力编号和转引闭包。补充 HSA.I4、WM.I9 的局部引用。已核空仅限身份能力，不免除特性判定。仅在重新审阅后用 `--export` 更新清单。

## 迁移中检查

在 lean 目录先构建，执行 `python -B audit/check.py BTX+.I9/能力1 Forward.btxI8`。用 `--pending` 列出全部未登记键，`--strict` 在未全部接入时失败。登记表每行是来源键、实际 Lean 名、直接调用者、关联定理。例中三种绑定直接传不同的来源和作用域给 solitary，沿引式查原文，分别以本局活卡求邻域。程序的局部核验操作返回内部死亡请求，不能作为玩家观察。

Export.lean 从已加载环境提取声明及直接依赖。review.json 保存源文件 SHA-256、版本、声明体散列、命题与传递公理。仅在完成人工核对后用 `--record` 保存新版本。只允许 propext、Quot.sound、Classical.choice。沿 main 反查可达声明不证明所有分支均可执行。运行见证与静态依赖分开核对。

[细分条件](branches.tsv)逐行给出原键、特化名称和一个或多个声明内的条件片段。[检查](branches.py)要求每个片段在给定定义内只出现一次，声明能从 main 追到。保存文件行号与内核声明摘要。例 `python -B audit/check.py F9/55.1 Forward.recover/单希全除外`。静态定位不证明该条件在任意合法制作下均可命中。开关矩阵的 9 种制作和 4 种开关输入由 tests/Config.lean 独立代入，核对初态与复原后四席初见。

[验收命题](Acceptance.lean)用独立的声明类型检查实际定理。`python -B audit/gaps.py` 核对[缺口清单](gaps.tsv)，把单纯引注、证明和例子从未细核的分支中单列，但不改动期望集合。即便受审摘要与二进制完全匹配，严格核验仍会拒绝缺失的全称定理或未完成的绑定。

## 副本负测

在 lean 目录运行 `python -B audit/negative.py`。2026-12-26 原样干净构建通过，拒绝遗漏事件效果段、轮内直接返回终局、重复键、重复声明、交换 FS 和 BTX+、新增规则、入口改接同结果函数、将投影定理缩小到剧作家、引入占位公理、删除 BTX+ 转换、引入自动自环及制造空域。Windows 链接关闭 PE 时间戳，受审产物按整个文件 SHA-256 核对。负测只在临时副本写入错误并重新构建，结束后清理副本。

[执行与核验记录](results.md)列出动态检查、逐步独立复算、各场景证据和仍未完成的验收条件。
