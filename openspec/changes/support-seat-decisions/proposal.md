# Proposal

## Why
玩家在选择时需要能直接执行的建议。相同局面下，剧作家与主人公掌握的事实不同，主人公能否协商也随阶段变化。

## What Changes
按当前决策者、时点和商议权限给出具体选择，允许省略解释。双方均优先选择能保证整场胜利的策略。未找到必胜策略时，最大化己方整场预期胜率，允许为后续轮回和最后一搏放弃局部收益。范围不含自动代玩、求解算法选型和界面设计。

## Capabilities
### New Capabilities
- `seat-decisions`: 按席位信息与商议权限提供决策。
### Modified Capabilities

## Impact
依据 [arc42 第 02、05、08、09 节](../../../docs/architecture/README.md)及 ADR-002、005、009、017、[018](../../../docs/architecture/decisions/018-seat-decision-visibility.md)。剧作家决策严格模拟本人权限，仅依据规则、本人制作表、当时公开信息和本人可见记录。禁止使用主持端全局历史或其他席位的私信。该要求约束决策器，不改变正向发布、主人公联合求解器或房间权限。公开表与商议时间见[规则正文](../../../facts/text/articles/156717aa7f6b1574.txt)。

