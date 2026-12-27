## Why

单机调试台持有全部秘密，无法直接作为玩家终端。按照 docs/forward.md 的 F4、F8 和现有引擎的观察受众、合法域提供多人测试。

## What Changes

增加主持端、分席页面、两步能力操作和公开盘面。保留单机调试。不改引擎、规则和求解器，不提供公网托管。

## Capabilities

### New Capabilities
- `seat-room` 分席观察和交互

### Modified Capabilities

无。

## Impact

仅影响测试台、启动入口、文档及其打包测试。