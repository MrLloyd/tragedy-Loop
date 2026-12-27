# G5、G6 与 G2 移动核对

在 lean 下使用 Lean 4.19.0，依次运行

```powershell
lake build Rules.DealProof
lake env lean Rules/DealProof.lean
lake env lean --run tests/Deal.lean
python -B audit/algebra/deal_mutation.py
```

表达从 Rules/Deal.lean 的 roots 进入。外部提供 blocked，类型是区域序列。G5.复原、G6.发牌顺序提交。G6.发牌消息与发牌同读。原主、牌种、正编号共同作实例键。G6.手牌、落点、张数供组合与单射的积域。G6.留证读取暗置前的盘，G6.增加与减少分别按当步所在位置重新取牌。G2.跟随的空序列表示直接移动冲突，单个空值表示无跟随。G2.移位的参数由通过该域的选项给出。G6.邪教对照先建有类型的参数及写入值，再按所选完整标签取回位置。

实跑 tests/Deal.lean 从九份制作经 Casting.parse 进入，逐项执行 Book.audit、query 和 commit。初次发牌在 FS、BTX、BTX+、MZ、MC、HSA、WM 的 J/H 分别为 10/8，AHR 为 12/9，LL 为 10/9。LL 样本仅一轮且选择 LL.R12。原先将 LL 的独立预期写成 10/8 被测试检出，依轮数和末轮授牌规则修正。九配置 36 个放置域都有首项。FS 改成两日合法制作，只取牌区相关步骤，共八次放置，禁密同号回手再置。全轨迹仍由 Flow 的实际阶段节点验收。

追加局部盘代入覆盖 21 种牌的回收去向、全体除外、再授新号、多希改友、同方向去重、横竖合斜、禁友兼禁移、幻想取区与旅者例外、邪教徒域和逆像、WM 在 2 和 3 的禁密差异、从者多跟随、禁行、封锁、免禁、仙人及 Q3 同异地。合成盘只检相应表达，不计为可达证明。

Rules/DealProof.lean 的 domain_progress 从普通牌实例包含、此前占位数和未被占用版图包含推出两项下界和组合域正基数。reusable_returns、unused_kept 是对实际回收子式的全称求值引理。对接可达归纳仍需证明具体实例前提由发牌与牌区更新建立。2026-12-26 13 时 18 分复盘中，直接拼接声明和定理遇到 Lean 递归深度错误，改用临时独立模块并重建依赖。13 时 23 分实测原模块 exit=0，唯一改动为非轮限牌明置后误入已用的副本 exit=1。两个单希标志分支都归结为 False。脚本退出时删除临时源及模块。
