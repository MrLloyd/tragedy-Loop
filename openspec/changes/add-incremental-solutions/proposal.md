# Proposal
## Why
第一轮盘面不能排除尚未登场的神灵与转校生。连续查询需要复用合法路径和剩余搜索，仍以全部观察历史为判据。
## What Changes
- 按方案三定义初始集和增量递归，先证明与原解空间双向等价，再启用本地续算。
- 依据 F2、F4、G5，神灵及转校生卡和 FAQ 4239b3、e8b117、10bf5e 保留制作参数与所有合法组合。
- 不改正向规则、观察权限、判同、分席服务及决策，不承诺有限穷尽。
## Capabilities
### New Capabilities
- `incremental-solutions`：在同一主人公视角续算观察历史及枚举阶段。
### Modified Capabilities
无。
## Impact
扩展 docs/inverse、架构决策、Lean 求解器及本地协议和回归。保留原始定义及原有独立查询。
