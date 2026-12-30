# 同层多路径观察分项复验

本项只核对 3.2、3.4 的有限观察层。依据[原始定义](../../../../docs/inverse/solution-space.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[核签](../../../../docs/inverse/joint-reuse-signoff.md)及[单项核验](observation-check.md)。实现见 [ObservationLayer](../../../Protagonist/ObservationLayer.lean)。

## 地址与观察

prepare 取同一版本和模式下已由 intake 受理的 Query、层号、局部余深、按原访问顺序排列的项与外部字典。Path 保存来源、分支槽序列、完整原串、全史标签和旧前缀长度 k。检查 k ≤ 全长 ≤ k+d。旧史不截日志。已知项重新解析原串，由 Flow.beginGame 和 replay 取根与末态。未知或未成功取证时只保留上界。prepare 不信任传入的 evidence。position 保证按实际输入下标取回同一 checked 项，即使两次出现全字段相等。上游仍须保证原地址顺序、旧前缀归属、授权和层号隔离。

每行的 S 值用 Key 编码层和下标。P 前缀下逐位置取 [ObservationRelation](../../../Protagonist/ObservationRelation.lean) 的门位及同一完整日志 0 至末点的组、各列游标。已知选项用 live，初见与所有整步检查在本项内合取。未知选项只有 ★ 门，尚无可枚举的具体日志。其他位置一律用 spare 填 ⊥。E 前缀下所有外部列按同一字典全积补齐，包括旁路，观察层不从外部值猜测具体历史。无外部列时积为单个空行。空字典、重复列或深度越界返回 none，不能解释为无解。空块仍有 S 列，没有备选行。

keys、total_row 和 layer_scoped 验证列序、无重复和读集。unique_tag 排除私有列或共享列冒充选择项。初域取未筛选整行的并。整行表按位置取并，失配只移除该位置的行。witness 直接提供同一行及 Models，未用空赋值推导存在性。stable_row 从稳定域中该 S 原子的支持反查对应项。unknown 说明未知仍可存活。只有 exact_item、original 在同一原串解析、初始化及成功重放证据下反向到原停点。右侧逐项核对 [Start](../../../Protagonist/Equivalence.lean) 与 [OriginalHistory](../../../Protagonist/Projection.lean)，不导入长证书。successful_edge 经 delta、edge_iff 与 fits_of_replay 检查同一成功史的边两侧。投影沿用授权删零和组序，静默不截断，保留原串和标签供最终投影。局部支持不授权发键。

## 恢复与调用边界

沿用 [Propagation](../../../Protagonist/Propagation.lean) 的 BuildScan、RowScan 和 pump。plan 以一元自定界串编码位置及外部积下标，每格一行，低位固定。恢复依赖原 offset 和 todo，不能把原来源表的高低位含义套到这里。built、restored 保持原始行序和重数。scan_safe 保持任意部分扫描的冻结域及恢复提交。paused、true_pause 对任意建表断点及两段出队额度保留共同真行。排空用 propagate_stable。初始化、字典积、原域和整格检查仍是一次操作，断点不跨请求使用。

[Search](../../../Protagonist/Search.lean) 的 begin?、search 和 [History](../../../Protagonist/History.lean) 的 Forest.inspect 上方才可能同时携带原地址、初见根和全史。可由上层单向依赖本模块，本模块经 Propagation、Input 到 Observation，反向导入会成环。现有调用没有完整位置绑定，也没有证据说明先重放能提前排除。未接入 Main、调度、协议或工作单位。未证明九配置上游覆盖、增量仅接旧史或跨表联合可达性。增深须从原域另建。无性能或发布结论。

## 复验

在 lean 目录使用 Lean 4.19.0 执行。

    lake -f protagonist.toml build Protagonist.ObservationLayer:olean
    foreach ($t in 'Queue','Row','Build','Observation','Layer') { lake -f protagonist.toml env lean "audit/joint/reuse/${t}Check.lean"; if ($LASTEXITCODE) { throw $t } }

[队列](queue-check.md)、[行扫描](row-check.md)、[建表](build-check.md)、[单项](observation-check.md) 共 117 条静态断言通过。[LayerCheck](LayerCheck.lean) 另有 3 条积断言和两组运行检查。[正式样本](../choice-events.jsonl) 第 1、85 行的 MZ、LL 制作重新序列化并保留两端空格，正式走至手牌，再由日志标签重放零步及 4、5 步。检查三单席和明示联合、同串多源、失配兄弟、未知、初见冲突、增深、共享列全积及断点恢复。跨席反序、同时与静默尾另用构造日志，只验证观察关系。未重放其他七配置。
15 项传递公理检查只见 propext、Quot.sound 和 Classical.choice。未构建 Rules.Certified。
