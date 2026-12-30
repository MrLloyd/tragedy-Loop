# 庚、辛、壬的正式终局证人

[边界表](boundaries.md)中三条路径均可达。步号从 1 起，含自动步，初始化不计步。每份输入两行，分别为 initialize 和从句柄 0 开始的完整 replay。根目录运行 `python -B -X utf8 decision/audit/special/check.py`。

|输入|第一轮分流前|跨轮及终点|胜者|
|---|---|---|---|
|[庚](../../decision/audit/special/庚.jsonl)|第 64 步主死，68 报失败，70 槽 4|尚余一轮，71 直接终局|J|
|[辛](../../decision/audit/special/辛.jsonl)|第 62 步报失败，64 槽 3|65 商议，67 复原，118 槽仍为 3，本轮未升槽，119 终局|0、1、2|
|[壬](../../decision/audit/special/壬.jsonl)|第 134 步报失败，136 已沟通五人，未锁胜|137 商议，139 复原，217 锁胜，218 自动终结|仅 0|

## WM 的共同前缀

两轮各一天，关闭决战和轮内商议。按[制作约束](../math/foundation/config.md)与[槽位表](../math/foundation/constants.md)，黄衣之王配医生祭品、小女孩邪教徒，无貌之神配职员巫师、女学生无面者，流言四起配男学生传谣人。医生是医院事故当事人，未达限。首队长 0 给小女孩友好 1，⑥声明第一项，邪教徒必拒。[重试问答](../../facts/data/faq/1d4cce2a3c38c8ec.json)允许再次声明。第 39、42、45 步拒绝分别升至 1、2、3。第 47 步辛结束，庚再声明一次，48 升至 4。

[黄衣之王](../../facts/data/rules/1dd60cb9e3c7cbf7.json)检查本轮是否升过槽，所以两局首轮都有独立失败依据。按[模组 WM](../math/forward/modules.md#wm)和[流程 G11](../math/forward/flow.md)，庚在⑨末另有发狂主死，轮末按当前槽失去余轮。辛无主死，复原清除轮内失败、升槽记录及筹码，保留槽值。第二轮不再申请友好，无新失败。两例没有降槽，单凭本对照不能排除误读历史峰值的实现。

## LL 的第六枚标志

两轮各两日，无通用决战开关。主线[巨大定时炸弹Z](../../facts/data/rules/71774563dbc655cd.json)配职员主谋、巫女魔女。[神话收集者](../../facts/data/rules/557be7ad31dea2bb.json)配女学生网络名流、班长密钥、刑警怪杰，刑警为医院事故当事人。超越世界线配小女孩传谣人，余三人为平民。固定抽取 BCA，未选最终计划，席 0 的 B 资格持续有效。

首日 J 在神社放密谋 +2。三席分别给女学生、男学生、医生加友 2、1、2。女学生能力完成后网络名流给同初区其他活人加友和不安各 1，小女孩、男学生因此达到 1、2。依次使用女学生、小女孩、男学生、医生，次日给军人加友 2 并发动。轮末魔女初区神社密谋 2 导致失败。复原清盘，五张不同卡的沟通和字母均保留。

第二轮两日给[职员](../../facts/data/characters/e590494969ec7284.json)加友 2、1。第 216 步席 0 声明，仍为五枚。217 剧作家选接受，⑥登记第六张，锁定席 0，无身份揭示。按[正文第 210、212、445、517、615 行](../../facts/text/articles/156717aa7f6b1574.txt)、[LL 判定](../math/forward/modules.md#ll)与[角色式](../math/forward/cards.md)，正常效果应公开身份，锁胜优先。[登记表达](../../lean/Rules/FriendlyDeclaration.lean)在接受时已写 completed，故用 friendUses、沟通、锁胜、揭示及下一标签共同核验。

## 证据边界

[离线检查](../../decision/audit/special/check.py)先核对[验收摘要](../../lean/audit/algebra/official-931c8fd1c8.json)、[清单](../../lean/audit/algebra/release.json)与本机正式程序。按[F4](../math/foundation/state.md)逐步累计日志受众投影，对照终局句柄回看的每个前缀和四席初见，另查制作仅 J、字母各自可见、放牌背面与翻面、轮末依据仅 J、单席选择组。逐局核对终局公告、控制点、outcome、原始域、有效域和后继页。

依据[架构第 02、05 节](../architecture/README.md)和[本人信息边界](../architecture/decisions/018-seat-decision-visibility.md)，完整制作和日志只用于本地测试，未接入策略、求解器或界面。观察对照依赖正式日志及其受众，只有列明的关键项另核手算预期。未独立重算全部规则、证明全域隐私或验收其他路径，不据此关闭[第 1、2 组](../../openspec/changes/support-seat-decisions/tasks.md)。
