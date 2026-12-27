## Context

单机文件持有引擎、样例和全局历史。多人需要独立的可信裁判。

## Goals / Non-Goals

玩家分席查看并输入。保留单机调试功能。无网络身份注册或托管服务。

## Decisions

采用 [ADR-005](../../../docs/architecture/decisions/005-seat-room.md) 的主持端。能力按原标签分组，重选不提交。

## Risks / Trade-offs

明文局域网要求信任网络与主持端。浏览器约每秒轮询。对局保存在内存中。