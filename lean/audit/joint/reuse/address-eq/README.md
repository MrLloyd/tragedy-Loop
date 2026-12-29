# 同一遍历在不同试算表上的逐票等价

在根目录用 PowerShell 运行，PATH 提供 Lean 4.19.0、Lake 和 Python 3.12。

```powershell
python -B -X utf8 lean/audit/joint/reuse/address-eq/check.py
```

[脚本](check.py)设 LEAN_NUM_THREADS=2，只构建 +Protagonist.Protocol:olean 及必要的 [SessionCheck](../SessionCheck.lean) 和[地址证书](../address/Proof.lean)。逐项输出类型和传递公理，只允许 propext、Classical.choice、Quot.sound。[新证明](Proof.lean)在 Joint.StepReuse.Traversal.Compare 下。依赖从验收指向既有定义，无新增执行入口。

## 结论和适用域

依[架构](../../../../../docs/architecture/README.md)第 02、05、09 节和 ADR-017，[原始解空间](../../../../../docs/inverse/solution-space.md)要求同一原串、同一合法整步历史解释单席或明示三席授权列及选择组。正向仍决定合法性和发布。本项只核对[后缀复审](../../../../../docs/inverse/joint-reuse-row-suffix-review.md)第 1.4 节的自适应请求。没有从票推断游戏规则或补发许可。未验证 Scope 也满足结构命题，实际授权仍须另外检查。

固定 Owner、验证位、Scope（含查询）、原写法、完整状态、深度、根地址及选项。左右 Trial 可有不同 base、delta、桶布局和任意旧票尾。[单步](../../../../Protagonist/StepReuse.lean)的 Cell.valid 保证同键答案唯一，错误和 ok none 也有确定值。Same 比较 delta 优先的逐键 lookup，允许同一格在两侧分属不同层。

- promptEq、treesEq 对任意两张起表给出 Twin。结果相等，Span 把两侧最终 newest 分别拆成新增段接各自旧尾。新增段按最新在前逐项比较完整 Key 和 Address，保序保重。反转两段即得发生序。
- 对任意键，末表查值相同当且仅当本段访问过它或起表查值相同。整列 miss 相同当且仅当起表在所有实际访问键上相同，此时两段完整依赖票相等，包含 answer。未访问键上的差异会保留在末表。
- promptTickets、treesTickets 在 Same 下直接给出 Exact，包含结果、末表 Same、两侧原证书 Unique 及 fresh 全票等式。exactSpan 可用于每一层。committedEq 另给出 StepReuse.commit 合并后逐键相同，不要求表结构相等。

## 证明路径

single 展开 request 并用 afterScope 分同键与异键。chain 用前段实际返回值相等改写续行，在各自的中间表继续。glue 按后段接前段拼票。路线相等给出分段长度，所以能从 miss 整列相等反推两段分别相等。后段重访前段键时中间表必已一致，首次触及才依赖旧 lookup。

[真实遍历](../../../../Protagonist/StepTraversal.lean)的 first 按原下标从左访问，首中立即停。allRows 先递归右尾，再按原下标和尾长访问左行。两根按余深归纳，覆盖全等、失配、零深、正规化错误、无子、执行错误与成功递归。map 保持票。没有假设请求序列相同。

[调度](../../../../Protagonist/Schedule.lean)的 vary 仅换 Trial，固定许可、初始化缓存、consumed、prior、turn、saved 及其他字段。rootedEq、dispatchEq、visitEq 接到 workEq，包含旧项、三种页、空位及初始化失败。oneEq 和 advanceEq 逐步拼接成功段。runEq 对任意额度给出同错或同 JSON 和同一 Cut，后者在两侧装入各自末表并满足整批 Span。错误无返回断面，未断言失败尝试的内部票已提交。Cut 只描述结果字段。

## 前提复核与反例

- [原证书](../address/README.md)的路径分离依赖站点、兄弟下标和执行与递归槽。issued 从安装许可的空表起，要求同计划连续成功批。旧尾任意时仅新增段内无重。没有发现该范围内的反例。[分桶反例](../bucket-chain/Bridge.lean)中同址同键两次仍满足 Calls，不能据此推地址单射或跨尝试唯一。
- coldWarm 从空表请求一次，再用所得表请求同址同键，先未中后命中。末表该键相同不足以反推票相同。相同 lookup 也不能保证 discard 后相同，例如一侧仅 delta 有格而另一侧仅 base 有格。
- 单独比较两列旧票总长会受不同旧尾干扰。空页与零深根都可无票，无法只凭票反解所有调用。重试、临查与正式计划同号不能拼作一条提交链。
- 这里只比较同一份 Lean 定义、同一类型下的不同值。没有证明两版源码、不同表示版本、编译产物或物理求值次数等价。未贯通协议 Memory 的跨请求提交与回滚、未重证全域规则忠实性或性能，不签结、不启用。
