# 同批置换

依据 [G2–4](../../../docs/math/forward/algebra.md) 和 [G8](../../../docs/math/forward/flow.md)。置换的是冻结同一盘上来源开始计算的次序。每个来源保留原有的持有者、序号、参数、私信和目标。相同请求按重数保留。先后阶段、输入位置和完整历史均有序。若交换两个来源的标签归属或删掉一项请求，本义务要求检出差异。

## 从生成到观察

1. [BatchOrder](../../Finite/BatchOrder.lean) 以全体来源号的任意排列派发计算。先求每个键的值，再按来源键组装。preserving 证明计算项的置换、长度与键唯一，jobs_exact 证明与原顺序的 map 相同。相同参数仍由两个不同键产生。
2. [BatchCollect](../../Finite/BatchCollect.lean) 的 batch_exact 用折叠归纳把上述结果与实际 collect 的求值方程连接。自由条件要求来源不能读其他来源的中间结果。计算失败、类型错误及空域亦包含在等式中。[BatchIndependent](../../Finite/BatchIndependent.lean) 的 omission 证明表内项、子调用和嵌套折叠的独立性检查有效。真正读取前值的有序折叠保持原序。
3. [BatchTrace](../../Finite/BatchTrace.lean) 用构造性推导将独立收集嵌入原表达的分支、复合、绑定、共享引用和折叠参数，sound 消去置换。table_exact 直接作用于 G8.组合，先换序产生每位当事人的参数，再求笛卡尔积和相容筛选，输入此时尚无已选请求袋。[BatchFacets](../../Finite/BatchFacets.lean) 的 menu_unchanged、event_unchanged 分别核对合法菜单、孤守共享词宽度和选后的移动与死亡请求。孤守合并次序由来源键恢复，字符顺序不变。
4. [BatchMachine](../../Finite/BatchMachine.lean) 和 [BatchChain](../../Finite/BatchChain.lean) 是上述等式的证明上下文。守卫、候选、预写、正式写及出口有各自的排列，按步亦可不同。选定键重排适用的守卫、写入和出口表达，调用正式的值求解、绑定、安装、转移、投影和记录。pending_exact、write_exact、finish_exact、attempt_exact、suffix_exact 分别将各结构还原到 Machine.normalize、executePatch、execute、step、replay。
5. through_observation 量化任意规则程序、任意起点、任意含触发或终止的输入串、任意席及任意截点。结论同时给出相同结果或相同错误、下一合法域、完整历史、截回投影及胜负。实际状态的完成位、延迟任务、触发来源与完整消息均在相等式内。through_observation 和 event_unchanged 的依赖均仅为 propext 与 Quot.sound。证明库不参与规则包执行。

## 实测

2026-12-26 15:00:21，在 lean 目录运行以下命令。

```powershell
lake build Finite.BatchFacets Finite.EventTracks
lake env lean --run tests/Events.lean
python -B audit/algebra/events_q3.py
```

局部对照用原顺序与反向顺序生成临时工和临时工？两套三人邻域，故意交换归属的故障副本不等。合并后宽 4，81 项均与正式菜单相同，提交 6 项移动保留 4 对卡位。再以实际 MC 医院事故入口检查 G8.组合 的逆序分量，重放主死、关键人物失败、愚者清不安和唯一事件完成。两例都核对完整状态与四席的每个前缀。合法制作 Q3 的 729→81 轨另见[事件证据](events.md)。
