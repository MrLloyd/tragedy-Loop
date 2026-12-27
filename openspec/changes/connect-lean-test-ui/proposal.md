# Proposal

## Why
测试台和分席服务仍运行旧规则，无法检验正式数学模型。

## What Changes
- 先清理旧运行依赖、整理证明索引，再统一接入正式程序。
- **BREAKING** 单机改用本机启动器，静态文件提供启动指引。保持无需互联网。
- 保留九配置编剧、撤回、样例及分席隔离。保持规则与求解器不变。
- 增加逐席角色查询、能力名与目标选择。移除旧 Python 规则目录、Pyodide 和 Worker，将历史复验移入临时目录。

## Capabilities
### New Capabilities
- `lean-test-ui` 让两种测试入口使用同一正式数学模型。
### Modified Capabilities
无。

## Impact
影响 preview、test-ui、本机启动与打包。依据 F2–F5、F8 和 ADR-002、004、005、007。
