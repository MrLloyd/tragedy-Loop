# 非终局的实际进展

在 lean 目录运行 `lake build Rules.Reachability` 与 `lake env lean tests/SpaceProgress.lean`。核验时实装表有 257 个节点和 203 个不同地址。`Rule.Progress.coverage` 直接检查全表出口，Lean 内核不依赖任何公理。`all_modes`、`tail_H`、`letters_H` 只依赖 `propext`、`Classical.choice`、`Quot.sound`。表变化须重新构建，数字只用于复核。

## 量化

`Rule.GameReach c s` 是由实际制作成功初始化并沿任意有限条原始单步到达的状态。由 `Rule.Invariant.installed_verify` 提供实装表的检查等式，`Rule.reachable_modes` 只需可达与未终局。它同时给出以下结论。

- `Safety.Progress` 给出实际生成的非空标签序列。任一标签属于该序列，当且仅当原始单步有成功后继。
- `Safety.Ready` 给出真实控制帧、唯一活动守卫、决策者非空、正域基数和每个合法输入的出口唯一性及可转移性。
- `Friendly.Evidence.ReviewedProgress` 给出筛选后实际菜单非空，标签保序且无外加项，每个有效标签都可通过真实 `reviewStep` 前进。另有 `Rule.reachable_progress` 与 `Rule.reachable_effective` 提供存在性推论。

没有假设 H、下一步有解、特定玩家策略、制作在样例中或过去已经按有效菜单选择。未终局的原始历史均适用。非法输入及已终局输入的拒绝属于协议约定，不在非终局合法输入的进展量化内。

## 失败点与排除依据

| 入口 | 失败情形 | 证明依据 |
| --- | --- | --- |
| 控制与守卫 | 未返回调用、未冻结同步、地址缺失、守卫缺失或重叠 | `Finale.round_prefix` 和 `round_flat` 从实际日志及实装出口归纳无余栈。`Progress.cases_of_nonterminal` 覆盖所有地址。各节点由 `decided_single`、互补、穷举或互斥组合证明唯一。七续第六段由 `Event.Evidence.unreachable_last` 从余段长度排除。 |
| 求值与域 | 未授权读取、缺变量、错型操作、根缺失、长度或因子类型错误 | `Invariant.reachable_layout` 导出所有可见字段类型和历史行完整。`verify_checked`、`checked_eval`、`offer_total` 沿实际表达、库及输入绑定推出总性和成员类型。 |
| 生成 | 空决策者、空抽取、空域、无可选结果 | `Progress.reachable_proven` 聚合 200 个地址。放置及回收见 `space-deal.md`。跟随、强制产品、可选结束、事件及友好各用实际来源证明非空。余下分流、推理和答题由 `dispatch_progress`、`reasoning_progress`、`Finale.answer_progress` 覆盖。 |
| 绑定及执行 | 配对长度错、预写或提交错误、消息与接收席错型、未生成后继 | `Safety.execute_total` 使用合法成员对应的 `Admitted`，先证预写、中间快照，再证提交与消息投影。每条命中出口都由 `Connections` 检查唯一与 `CanLeave`。终局出口另证胜者非空。 |
| 筛选 | 筛选根错型、额外行、筛后空域 | `Friendly.Evidence.review_total` 对所有实装审阅点证明真实子列及非空，其他点保持原菜单。`reviewStep_iff` 复用原始后继。 |

## 决战与跨步字段

从制作 `F2.选择` 和 `F2.日历` 的真实校验取出主规则及附加规则限制。字母表从实际抽取写入，任何非空分配均是 LL 的六种双射之一。三位排除规则不能同时落入所选规则，所以即使没有抑制条件，资格仍至少保留一席。分流检查四种结局，已有胜者优先，空胜者时只可能转入下一轮或决战。商议放弃与正常决战的资格写入分别被验证，`locked_reach` 沿真实边追踪锁定直到判定。C 推理还须从入边提取被排除的 C 席及相应字母，日历非空时由当事角色推出字母表非空，日历空时即使字母表也空仍有唯一的零宽序列。普通答题由余题与作答登记证明域非空。

负测覆盖缺入口、伪造字母写入、遗失资格、错路推理、三席同时被排除、重复字母和零宽与正宽空字母表。
