# Proposal

## Why

正向规则写在数学稿里，运行时由 Python 再实现一遍。目标是让数学模型本身成为可运行的正向引擎，使每条规则的数学定义、证明引用和实际执行指向同一份 Lean 4 声明。

## What Changes

- 将四席 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL 的完整正向语义写成可计算的 Lean 定义。正式入口直接使用这些定义，从制作校验、开局、逐步分支、同时结算、历史投影一直运行到终局。
- 为每个有独立语义的规则分支指定唯一可执行定义或带实参绑定，支持沿式号查执行声明、沿声明反查条款。通用算子允许复用，每个引用保留独立作用域。证明直接约束运行中的定义。
- 交付可独立构建的本地程序、机器检查的定理、双向核对工具和脱离 Python 的整场验收。只做映射表、试点或用 Lean 调用原引擎都不能交付。
- **BREAKING** 正向引擎的正式执行入口改为 Lean 构建产物。保留现有 Python 版本供迁移比对及未迁移的旧调用者使用，明确标注其版本和验证边界，不作为正式入口的后备实现。
- 范围外包括求解器、HTML、测试台与分席界面迁移、其他人数、单本特规、修改事实或裁定，以及证明 Python、编译器和操作系统本身。

## Capabilities

### New Capabilities

- `executable-forward-model`：可独立运行和机器核验证明的正向数学模型，每条规则从数学定义到实际执行可双向定位。

### Modified Capabilities

无。当前尚无已归档生效的规格。沿用活动变更 `formalize-forward-rules` 与 `implement-forward-rule-engine` 的规则和行为要求，本次新增对可执行定义本身的要求。

## Impact

- 规则依据为 [数学稿](../../../docs/math/README.md)、[来源、D 和 Q1–Q3](../../../docs/math/coverage/index.md)及 `verification/math-lock.json` 锁定的版本。依 [来源约定](../../../facts/canonical/source-policy.md) 只读核查。原文、项目裁定和待验证假设分别记录。
- 增加 Lean 4/Lake 构建、引擎调用协议、声明索引及验证记录。更新根目录说明和架构决策，明确 ADR-002 的职责与 ADR-003 中被替代的执行方式。复用现有独立复算输入与预期，保留历史报告。
