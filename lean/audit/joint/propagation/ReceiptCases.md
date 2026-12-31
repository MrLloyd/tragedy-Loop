# 制作前的跨席组序实测

依据[主核签](../../../../docs/inverse/joint-receipt-signoff.md)。在 lean 下用 Lean 4.19.0 执行 `lake -f protagonist.toml env lean --run audit/joint/propagation/ReceiptCases.lean`，退出码 0。核对[测试](ReceiptCases.lean)、[夹具](BoundedInputs.jsonl)和 [Schedule](../../../Protagonist/Schedule.lean) 及 [Receipt](../../../Protagonist/Receipt.lean)。

[测试](ReceiptCases.lean)仅给 intake 传入授权查询。正例取原史观察，变体只改 choiceGroups，消息列保持全等。先在同一计划未合取组序的 CastStage.select 中找到有值原位，每个变体核对该原位与原始制作族同值。再单独调用 Receipt.keep、Session.selectCandidate、Session.pickSlot。H 用 turn 0，F 用 turn 1，均为 cap 0、原位 0。两路均核对保留票的内容、深度、地址或暂缓页的版本和原 turn。每次以原域大小为下标复验外空洞。

|原史与变体|回执前的盘面消息数|原制作检查|现行 H 和 F|
|---|---|---|---|
|第 2 行 FS-候场，checks[2]，0 后接 1|17、32|有票|保留原票|
|同列反序|32、17|有票|暂缓原页|
|同列合组|同组 17、32|有票|暂缓原页|
|第 15 行 07-MZ-2，checks[0]，席 2 末两组重数 1、2|45、45、45|有票|保留原票|
|同列末两组合为重数 3|45、45、45|有票|保留原票|

五次外空洞都保持为空。MZ 合组仅表明此时计数无法区分，仍须按实际步的组列核验。上述测试不声称原位 0 就是构造该观察的合法剧本。
测试时 Schedule 源文件 SHA256 为 `e249a1225c3741b2a3ad4f47a417c9d6e7ab65ba47154bb4005ba0d6628ba60e`，Receipt 为 `9465cf8f64852ae45609e29bd2b03da9d9aaca2f8d9fc06f790e372dba000694`。
