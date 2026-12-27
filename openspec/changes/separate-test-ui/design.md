## Context
两种测试入口共用表单和引擎。
## Goals / Non-Goals
替换页面不影响引擎，不扩展求解或规则。
## Decisions
沿用 ADR-004。独立 UI 目录通过 JSON 传输，避免两套页面重复计算。保留原有启动命令。
## Risks / Trade-offs
接口调整需重建离线包，同时验证分席入口。
