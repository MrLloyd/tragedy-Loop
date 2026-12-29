# 制作族隔离验收

本项按[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[数学证明](../../../../docs/inverse/joint-family-reuse.md)和[独立复审](../../../../docs/inverse/joint-family-review.md)实施。限 3.3、3.4 的制作族。输入仍为单席或明示授权三席的初见、完整消息和组序。解空间中的每份合法原串与每条相容整步史均按原地址访问。没有使用主持端资料，未改正式正向、搜索、协议、关系或发布清单。

## 全称等式

- [Casting](../../../Protagonist/Casting.lean) 的 Make.noHermit_iff 把可计算守卫等同于所有实际 delayed 名单的 board 第一投影不含精确名称“仙人”。按 [F2](../../../../docs/math/foundation/config.md)，缺席时无此参数。extras 的限度为缺省单元族。assemble_zero 对任意槽谓词、结构顺序、收缩开关与自然数层成立。先替换闭包内的附参，再对同序 map、flatten、过滤与交错取同余。整族等式可对 size、describes 及任意 get i 取同余，直接保留空洞、重复与越界。
- [Schedule](../../../Protagonist/Schedule.lean) 的 Plan.family_zero 用实际计划实例化。Session.start 对 makePlan 的结果一次 let 求零层，initial 与 Plan.Shared 共用值。生成的 Schedule.c 中两个互斥的对象所有权分支各一次调用 Plan_family 和 Make_noHermit。blocked 显式置空。Session.layer_eq 对任意会话成立，包括替换 initial 和空条目。Session.page_eq 展开实际 page，正层无条目按原层构造，有条目用 property，均在原下标以 q.budget a.cap 调用 examine。提示仍读 initial，原串仍交 universal。
- forget 只置空新增字段。空条目表示任意旧会话，重复置空不变。page_forget、batch_forget、advance_forget、run_forget 证明投影与实际调用交换。prior 非空先续行，成功按原 accept 更新 saved、prior 和 turn，失败保留同一错误。任意额度的返回 JSON 与全部未决字段不变。
- [Main](../../../Protagonist/Main.lean) → [serve、request、handle](../../../Protagonist/Protocol.lean) → start 或 blocked → run → advance → one → batch → page。more 复用当前会话。追加校验后重新建计划，只传旧 saved 作 prior。仅记录更新 recorded，临查丢弃试算，拒绝和失败保留旧会话。协议分支为源码核查与实测，本次未另证协议序列化全称定理。

## 本机复验

在 lean 目录、Lean 4.19.0 下执行。解释运行较慢。

```powershell
lake -f protagonist.toml build protagonist Protagonist.Equivalence Protagonist.Fairness Protagonist.Projection continuationCases
.\.lake\build\bin\continuationCases.exe
lake -f protagonist.toml env lean --run audit/joint/reuse/FamilyCheck.lean
```

[专项验收](FamilyCheck.lean) 的九项新增定理传递公理均仅为 propext、Classical.choice、Quot.sound。另用 lean -c 生成验收 C，以 leanc 链接 continuationCases 响应文件中除原测试主模块外的依赖对象，实跑通过。spent 替换 initial 为空后前四项无命中，第五项取 (1,0)，与深度 4m+17 直接核验的非空原串和路径序相同。same 追加带一项 prior，第六项才完成首个正层。另测合成仙人盘面不存条目、近似姓名和地点不误判、冲突为空。既有 Continuation 封闭域两键、旧命中失效、静默重试、X=100003 和 256 地址均通过。

真实 protagonist.exe 以 spent、same 的三列按序补显式席号，授权联合，work=1。打开、临时追加、版本 9 续算、正常追加、版本 1 续算、版本 2 续算依次返回版本 1、空、1、2、2、2，结果数 1、0、0、0、0、1。两次错误版本均为 invalid。未补席号时请求被拒绝。

仍依赖同版正向合法性、可达求值成功与观察投影忠实。未证明物理性能收益，未独立复审本次实现，未做整组共享或 36 条复测，不授权启用。

单独构建 Equivalence、Fairness、Projection 通过，无需改动既有证明。核对 Session.history_union_iff 和 Session.key_union_iff 的 Covered 前提，以及两者与 per_history、report_iff 的传递公理，均仅上述三项。解释执行专项时耗时较长，在本机编译版跑通后停止了解释进程。
