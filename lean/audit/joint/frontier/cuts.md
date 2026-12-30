# 正常切点逐行实测

对应[切点矩阵](../../../../docs/inverse/joint-frontier-cuts.md)和[任务 2.2](../../../../openspec/changes/implement-joint-incremental-frontier/tasks.md)。在 lean 目录中，用 Lean 4.19.0 与 Python 3.12，先构建同版程序。驱动沿用同版正向及 Observation 对象，重新编译切点和试验文件，临时链接的验收程序随试验清理。

~~~powershell
lake -f protagonist.toml build protagonist
python -B -X utf8 audit/joint/frontier/cut_cases.py
~~~

[驱动](cut_cases.py)只在完整通过后写[逐例记录](cuts.jsonl)，可指定 0、12、silver 等案例单独跑且不写文件。[验收](CutCases.lean)以正式模型重放[21 份输入](../../isolated.json)，增加 WM 第 12 例连续两次声明被拒后的停点和[MC 银弹](silver.json)小女孩、黑猫两条路径。银弹第二条只修改当事人。600 步上限只在这一项验收中使用，抵达上限即报错。正式 choose 只读候选事件投影，验收的路径步号和控制点不进入程序。

## 结果

24 条路径上共 468 对正常边界，按单席 0、1、2 和明示联合逐项检验 1,872 次，含 1,008 次存在多个整步位置。另对每一项检验同目标取最后一步。每条正常记录依次给出路径名、起止边界、两个实际步数、四份对照。每份依次保存各席累计消息数、选择组数、独立求得的共同位置降序列及实际选择的版本与位置。版本 2 为旧正常记录，版本 1 为更早记录。独立检查直接数每条原始事件的授权消息及非零组，目标来自该路径前缀，故按[主证明 §3.2](../../../../docs/inverse/joint-increment.md)长度交集即可核对内容相等的位置。

|起点|终点和次数|
|---|---|
|R|L 37|
|L、N|P 分别 37、3|
|P|A 40|
|A|M 40、K 40|
|M|K 40|
|K|F 40|
|F|D 3、E 37|
|D|D 1、E 2|
|E|J₇ 36、W 2、N 1|
|J₇|W 23、V 11、N 2|
|V|W 11|
|W|C 13、T 23|
|C|R₀ 13|
|R₀|R 13|

- WM 拒绝在第 39、42 步，第一次拒绝投影在第 39、40 步均相等，四授权均选第 40 步。
- 两次三席错位由 FS 首席放牌后列及另两席放牌前列构造，目标 K 取实际④末。旧列无共同位置，程序选更早 A，无 A 时选根。
- 银弹案旧公告取小女孩，目标取黑猫效果收束。授权列和组均验证旧记录是前缀，公告同一步增槽导致四种授权下都没有对应旧公告的整步。均选 E 的第 38 步，缺 E 时选根。

[切点实现](../../../Protagonist/FrontierCut.lean)中 at_iff 将日志位置与真实路径拆分等同，recognized 保证有整步即识别，nearest 排除更新的命中及更长的同版切点，root_iff 反查根选择，unchanged 检查同目标。Lean 的 #print axioms 显示 at_iff 只依赖 propext、Classical.choice、Quot.sound，其余四项只依赖 propext、Quot.sound。矩阵的每个起点均有实测，未逐一走遍所有中断分流。此处验收单条路径上的 choose，不替代完整会话的跨批覆盖和零重搜验收。

当次 SHA-256 记录如下。

|文件|摘要|
|---|---|
|FrontierCut.lean|400C8CA8350B2503C3BB114755C06B672E39CA4882C670A260A8C2FCAD11B85C|
|CutCases.lean|6A41A7DEC4CC9CD630B5ACE0B795DA4AEA326EA56D1D5EF9AAE34B11764CEB6B|
|isolated.json|92DB43DA9A95765991859F20715DF5C18C55E6AE5768C72B08907C869A8A8E20|
|cuts.jsonl|C1F8C5BFE0992149E757928E830DFE9F8EC5044EB3EE6176CD4E1AF0B1A22110|
