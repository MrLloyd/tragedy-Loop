# 程序入口与执行行复核

运行 `python -B -m verification.branches`，先核对结构索引和写入边界，再用 Python 3.12 的 sys.monitoring 执行全部单元测试。统计函数内的赋值、调用表达式、条件入口、循环、匹配、跳转与返回行。类声明、导入、类型标注、文档串和显式抛错不计。

|模块|检查行|未执行|
|---|---:|---:|
|actions|135|0|
|algebra|203|0|
|bindings|14|0|
|combine|72|0|
|config|168|0|
|ending|134|0|
|engine|102|0|
|events|300|0|
|friendly|263|0|
|observe|65|0|
|opening|89|0|
|optional|127|0|
|phases|243|0|
|state|78|0|
|tables|21|0|
|values|22|0|

共 2036 个执行行。命中条件所在行不能单独证明条件两侧正确。分支依据另见[结构审计与保持性](forward-proof.md)，测试区分局部构造与合法前缀。
