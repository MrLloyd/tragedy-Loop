# 项目协作

使用中文沟通。
在 PowerShell 中以 .\openspec.cmd 调用本地 OpenSpec。功能变更按 openspec/config.yaml 管理，重要架构决定写入 docs/architecture/decisions/。
facts/ 保持只读，查规则先读 facts/AGENTS.md。区分事实、产品需求和待验证假设。
默认本地工作，不要求 Git 提交或远程协作。

## 每次任务必读与架构验收

- 主 Agent 和每个子 Agent 每次开始工作前，必须实际打开并通读当前仓库的 [README](README.md) 和 [arc42 架构文件](docs/architecture/README.md)，不得以记忆、摘要或旧代码代替。按第 09 节查阅任务涉及的架构决策。 必须遵守第 02 节的[架构约束与验收](docs/architecture/README.md#架构约束与验收)。

## 多 Agent 协作

每个任务由主 Agent 统筹，授权主 Agent 根据任务需要自主调用子 Agent，无需额外确认。

- 复杂任务优先拆分，独立子任务并行执行。
- 子 Agent 遵守项目规范，在分配的职责范围内工作，避免修改冲突。
- 数学证明采用独立推导与交叉审查机制，由主 Agent 划分证明目标，子 Agent 分别承担证明、独立验证或反例搜索，主 Agent 负责核对证明的完整性与一致性。
- 主 Agent 负责协调分工、整合成果、最终验收及向用户汇报。
- 简单任务可由主 Agent 独立完成。

## 临时文件清理

任务结束前，核对正式成果已保存，清理本次任务创建且不再需要的临时文件和空目录。仅清理来源及路径已确认的项目临时文件，保留用户文件、正式验证记录和 facts/。清理后检查结果，若受阻则说明残留路径和原因。
