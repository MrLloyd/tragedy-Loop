## Context

引擎采用 ADR-003 的 Python 实现。

## Goals / Non-Goals

离线调试，支持换席。无远程访问或保密承诺。

## Decisions

采用 [ADR-004](../../../docs/architecture/decisions/004-test-page.md) 的独立 Worker。页面只渲染和提交，适配层持有历史，调用现有引擎。

## Risks / Trade-offs

内嵌运行时增加体积。引擎变更后须重新构建。