# G3 实物格、转移竞争和护卫上限

## 御神木、心理医生同批

[既有裁定](../../../facts/text/references/e0c74efbf4909132.txt)第 18 行规定两者涉及同一枚不安时应消失。[G3](../../../docs/math/forward/algebra.md)第 47 行规定普通扣减先占用，转移至多取剩余量。[原模型分组](../../Model/Phases.lean)第 37–42 行令两项同批，原模型[结算](../../Model/Batch.lean)第 53–78 行以扣除普通移除后的数量限制实际转移。

固定 MC 阶段 5，EX 为 1，御神木为主谋、医生为心理医生，护士同区。御神木选向护士转出 1 枚不安，医生选移除御神木 1 枚不安。冻结数为 1 时两处结果都为 0。冻结数为 2 时护士获得 1，树为 0。冻结数为 3 时两处各有 1。保留两条原始参数、来源、移除和私信。转移护卫时医生移除不安不影响护卫，唯一一枚从树交给护士。

[五强制](../../Rules/Forced.lean)保留原始 `jointChoice`。每个来源的申请在原盘实际格上汇集，先考察同格全部扣项。只有附带原格扣项的转入需要足额，普通增加不受其限制。扣项仍由 G3 统一截至 0。2026-12-26 17:17:30 执行 `lake env lean --run tests/EventsResources.lean`，16 例通过。每例由实际选择到实际提交，交换来源顺序再复测。两名心理医生的情况为扩大竞争的局部合成压力例。负测在完全相同的前缀和选择上撤销余额检查，护士确实多出 1 枚不安。

## 形式核验边界

- [StockCell](../../Finite/StockCell.lean) 逐笔对应 `Stock.total`，任何重复数量均保重。未在持有或增加侧出现的格净量为零，单独扣除不产生新格。
- [StockTransfer](../../Finite/StockTransfer.lean) 对任意完整联合行实现 `debit_exact` 与 `credit_exact`，直接核对正式表达的求值。[StockTransferLaw](../../Finite/StockTransferLaw.lean) 对任意排列证明净量不变。在一个单位转出、其它来源为普通项时，实际转入为 `min (n-d) 1`，原格再扣恰好该数。
- [StockBalance](../../Finite/StockBalance.lean) 的 `balance_exact` 从同一快照的三个实物表推出实际求值等式。输出恰为去重涉及格中非零结果的列表。按种类限定版图上限，置换任一输入只允许置换输出。
- [StockLimit](../../Finite/StockLimit.lean) 和 [StockCertificate](../../Finite/StockCertificate.lean) 证明移除、新放和转入后唯一实物护卫的保持条件。[StockDeath](../../Finite/StockDeath.lean) 对任意耗护序列证明仅按格扣除，删除零项，不改变其余身份或实物计量。两条结果均从规则表达逐步推出。
- [EventStockGraph](../../Rules/EventStockGraph.lean) 核对全部实际写点，包括复原预写、决战重置、死亡、普通提交以及按死亡请求是否为空分流的任意能力。持有表初值正确；普通提交分支仍须从真实选择生成处独立证明增加键和护卫余量，`token_step` 暂列此项为前提，不将其视为已完成。
