# Proposal

## Why

首盘每个候选多次进行制作校验和观察匹配。已有合并查询的全域定理依赖原始对角线，默认分页需要独立核对。依据 [F2、G5、G6 与逐席观察](../../../docs/inverse/opening-rules.md) 和 [原始解集](../../../docs/inverse/solution-space.md) 审查。

## What Changes

- 先证明首盘的构造覆盖、按观察共用判断及交换副线的适用条件，再实现可核验的复用。
- 保留每个原有分页下标、两种有序副线、身份来源和变量。不改变正向规则、其他截点的增量缓存或主人公权限。

## Capabilities

### New Capabilities

- `opening-checks`  首盘分页的等价核验与共享。

### Modified Capabilities

无。

## Impact

只涉及求解器、数学与验收记录，保留独立原始定义和单页对照。无外部依赖。
