# 新版正向规则绑定复核

导出 SHA-256 为 `6c70fdb7bc5daa16782b75bc03ad169b3e6d6fd63c4e6ce007d5c9f31b18824f`。[图](expression-graph.json)含 297 个公式、257 个节点、发布式和有效筛选式。按完整路径与旧导出 `e83f45e0…` 比较，根集合相同，变化涉及 37 个公式、53 个节点和发布式。语法节点为 165739，调用边为 2108。

[绑定表](binding-index.tsv)保留原始 2477 个键和旧分类，其中静态 869 项。按[范围](binding-scope.json)反查，正式闭包 513 个根全部有依据，另有 8 个辅助根和 35 个未调用对照式。未调用的 G4.死时消息不能代替实装的 G4.死时全消息。原位置指冻结稿，现行语义定位见下表。裁定增补与原始来源分列核查，不改写冻结稿。

|原键与现行依据|本次核对的装配关系|
|---|---|
|G3/55.3–5、G6/42.6。[从者](../../../facts/data/characters/ff7a5b572d8e564f.json)、[孤守](../../../facts/data/faq/00443cb113e9a719.json)、[能力移动](../../../facts/data/faq/e488b944c35faef0.json)及 [G3 实移裁定](../../../docs/math/forward/algebra.md#实移结清与跟随)|[移位](../../Rules/DealMove.lean)先取直接实移，原位置保留给跟随资格。④在方向步先公示，⑤⑦只在多选时拆分。21 个前步写 settledLoc，16 个收束分支同时清该列、写最终 loc。[公开盘](../../Rules/History.lean)分别取冻结和当前的公示位置。|
|F4/28.3、36.3–6。[医院事故 Q24](../../../facts/text/references/5d1ec028d9ca8bc2.txt#L57)及 [F4 同批公示](../../../docs/math/foundation/state.md#同批公示)|发布式仅从全席结果抽取盘面、揭示、主人公死亡和失败。[死时](../../Rules/Dusk.lean)按冻结的实际主死抑制同批失败公告，保留登记。[轮末](../../Rules/Cycle.lean)有独立依据时检查此前是否公开失败。|
|F4/31.1、32.1。[Q400](../../../facts/data/faq/bd92ec86ba1479f6.json)、[ADR-019](../../../docs/architecture/decisions/019-choice-order.md)及 [F4 选择分组](../../../docs/math/foundation/state.md#选择分组)|Q400 支持双临时工同时结算。告知关系依项目裁定。[协议](../../Rules/Protocol.lean) groupedView 用同一前缀取各授权列和非零回执向量，旧 view 单独只给初见和消息。[联合观察](../../Protagonist/Observation.lean)使用同一 choiceGroups。此项位于协议层，未计入图内的发布式。|
|F3/16.1–3、G7/70.2–4、K1/19.1。[G7](../../../docs/math/forward/flow.md)、[AHR 与 WM](../../../docs/math/forward/modules.md)、[巫师](../../../facts/data/faq/10462858a9fdbc8d.json)及[结束裁定](../../../facts/text/references/07e7322795e9c687.txt#L130)|[拒绝判定](../../Rules/FriendlyDeclaration.lean)自动与可选分支均仅在接受时写两份登记。后段、续尾、内外层完成不重扣。[事件续段](../../Rules/Event.lean)遇中断与完整走尽分别返回。[完成点](../../Rules/Friendly.lean)在结束要求下不新开可选升槽。33 个带阶段判断的事件段中，[选择席](../../Rules/EventLayout.lean)的覆盖条件为调用、AHR、阶段⑤三者同时成立，结果为 J。|

在 lean 目录复验可运行以下命令。第二条同时检查实装子路径与原键的对应关系。

```powershell
python -B -X utf8 audit/algebra/sources.py
python -B -X utf8 audit/algebra/bindings.py --key G3/55.3 --reverse "节点/22/31/方向/effect/patch/3/1"
```

[检查器](bindings.py)保留既有缺项、错位和引用负测，新增将⑤傀儡 AI 改给 0 席、拒绝仍耗次两份副本，均在实参核对处被拒绝。上述结论限于来源、装配、静态字段、所述子式和协议调用关系。可达性、行为、定理及隔离构建须由各自验收另证。
