# 区域、死亡、来源尾和日末的核验

2026-12-26 14:19。事实约束取 [G2–4、G10](../../../docs/math/forward/algebra.md)、[G8、G9、G11](../../../docs/math/forward/flow.md)、[K](../../../docs/math/forward/cards.md) 和[各模组](../../../docs/math/forward/modules.md)。WM 固定预期及两个程序的复跑另见 [death-wm.md](death-wm.md)。各条公式通过 Calculus.Eval 求值，状态读写使用 Machine.step 的限权快照、预写和提交。

## 对照

|来源|表达和实参|证据|
|---|---|---|
|G8、G10|[Death](../../Rules/Death.lean) 以医院绑定 FS.E2、BTX.E2、BTX+.E2、MZ.E4、MC.E4、WM.E2、AHR.E2、LL.E3，以都市绑定 MC.E7。每行绑定区域、来源号、实际活卡位置、虚位、版图密、LL.R2 位及绝望和希望|[DeathArea](../../tests/DeathArea.lean) 逐行核对密 0、1、2、3，AI 调用，改绑与增加新区域的实验包。正式包同一性拒绝实参漂移。虚位只改事件查询，修正只读实位|
|G3|[DeathBatch](../../Rules/DeathBatch.lean) 目标袋保留来源和重数，先算不死、护卫和替死余量，再联算从者与军人。[DeathFlow](../../Rules/DeathFlow.lean) 冻结一次，耗护、复活、要求、死亡边、标志和死时能力同批写入|[DeathArea](../../tests/DeathArea.lean) 含同卡多项、受护者自身免死、替死叠加、军人保护、LL 死亡后复活留标记。生产消息由 F4 实际盘差分及新增主死与失败位产生|
|G4、MC.I10、MC.E4/E8|[Dusk](../../Rules/Dusk.lean) 尾判、[DeathTrigger](../../Rules/DeathTrigger.lean) 死时来源、[Event](../../Rules/Event.lean) 同批与返回|[DeathFlow](../../tests/DeathFlow.lean) 医生关键人物与护士愚者，密2、护士不安5。事故同死，主死与失败并存，无余段，完成一次且清不安。猎奇杀医生，余段被截，完成0且留5。重复返回不重计。[Events](../../tests/Events.lean) 另由局部日历入口走到七步尾，G8 发生时分别先升 1 和 2|
|HSA 地缚与附身|[DuskFlow](../../Rules/DuskFlow.lean) 冻结旧宿主，附身死亡按来源逐项提交，取下按原序号覆盖|[DeathFlow](../../tests/DeathFlow.lean) 初值 [库存、医生、医院、医生]，地缚可选医生及护士。选护士，医生受两击耗一护后死亡。正常取下得到 [库存、医院、护士、医院]，若医生为关键人物就因失败中断，保留 [库存、医生、护士、医生]|
|WM.I5、I9、I10、G9/G11|[DuskRequests](../../Rules/DuskRequests.lean)、[DuskFlow](../../Rules/DuskFlow.lean) 收集参数积，死时揭示与升槽后进入任意。正常结束才按实时槽提交发狂，轮末失败另判当前阈值|[DeathFlow](../../tests/DeathFlow.lean) 16 组初值 2/3/30/31、保护两值及决战两值。另走九强制、杀人狂死亡、深潜者揭示、J 结束、主死和四席消息|

## Lean 证明

- [Finite/Death](../../Finite/Death.lean) 的 `tally_exact`、`tally_perm`、`reduce_damage`、`damage_conservation`、`hero_exact` 覆盖任意目标的重数、置换、截零、护卫及主死判定。
- [Finite/DeathArea](../../Finite/DeathArea.lean) 的 `location_exact`、`gather_exact`、`level_exact` 和 [Finite/DeathPlot](../../Finite/DeathPlot.lean) 的 `plot_exact`、`area_exact`、`instance_exact` 对任意实位、虚位、实物与来源给出区域效果等式。按立式引用的地址进行组合，给定正式区域共式后，实例体的求值定理不要求运行成功前提。
- [Finite/Dusk](../../Finite/Dusk.lean) 的 `completion_exact`、`interrupt_exact`、`close_exact`、`route_exact`、`no_cap` 等证明完整布尔和自然数参数域上的返回判据、日末条件、轮末分流、真实升槽。测试脚本中打印的六个核心声明仅依赖 propext 与 Quot.sound。

## 复跑与边界

在 lean 目录运行。

```powershell
lake build Finite.DeathPlot Finite.Dusk Rules.DuskFlow Rules.Event
lake env lean --run tests/DeathArea.lean
lake env lean --run tests/DeathFlow.lean
lake env lean --run tests/Events.lean
python -B audit/algebra/death_wm.py .lake/build/bin/algebra.exe
```

这里的局部日历代入只预置冻结初盘，后续边全由统一机器执行。WM 双开关从制作到终局已核对 71 和 74 步。HSA 两局在 14:13 以 d1d3076954a1 复核 67 和 78 步，全部标签、消息、四席和胜负相同。整体可达归纳和全分支终止仍须另核。当前未发现新增有效无限路径。
