# 两轮回边界与记录核对（1.2 至 2.2）

## 手算输入

沿[时点表](timing.md)取 L=2，H={0,1,2}。下列从指定边界开始，条件是给定的结算输入，不是向策略提供幕后事实。未构造从制作起逐标签到达这些点的证人。

FS 假设启用[守护此地](../../facts/data/rules/4cc469da25752c53.json)，无主死、旧失败、其他失败或锁胜。轮末学校密谋数为 p，则失败位为 [p≥2]。对照[模组 FS.R2](../math/forward/modules.md)、[轮末依据和出口](../../lean/Rules/Cycle.lean)及[余轮公式](../../lean/Rules/Dusk.lean)的 route、branch。d 为公开决战开关。每行独立。

|路径|第一轮末及转移|第二轮或决战|最终胜者|
|---|---|---|---|
|甲|p=1，失败位 0|无后继|H|
|乙|p=2，失败位 1，余 1，商议继续|复原后重新累积到 p=1，失败位 0|H|
|丙|同乙，d=0|p=2，失败位 1，余 0|{J}|
|丁|同乙，d=1|p=2，余 0，决战准备，四个单面题逐个正确，余题 4→3→2→1→0|H|
|戊|同丁|同丁至决战，第一题错误即停|{J}|
|己|d=1，第一次商议一致放弃，未复原|直接普通决战，首错|{J}|
|庚|改 WM，第一轮末已失败，槽 4，d=0|余 1 作废|{J}|
|辛|改 WM，同庚但槽 3，保持已有失败|保留余轮，第二轮无失败|H|
|壬|改 LL，第一轮失败，未锁胜|第二轮⑥，席 0 仍为有效 B 背叛者，对应规则开启，未拒友好使不同沟通标志 5→6，效果前锁胜|{0}|
|癸|LL 两轮失败，均无锁胜|最终资格锁定，仅席 1 为有效 C 背叛者，独答全对则停，若错转普通且全对，若再错则停|分别 {1}、{0,2}、{J}|

WM 分流读轮末当前槽，不能用历史峰值。LL 参见[正文 210–212、517、534](../../facts/text/articles/156717aa7f6b1574.txt)、[资格与整组判定](../../lean/Rules/Finale.lean)。丁戊按[流程 G9](../math/forward/flow.md)四卡九身份例，域大小依次 36、27、18、9。表中对错只作正向反馈。不能在答前把正确项交给策略。所有终点按 [Protocol.menu](../../lean/Rules/Protocol.lean) 的 none 分支无标签，无讨论。

## 逐步检查乙

1. ③主人公 0 暗放在医院。横、竖两条假设在翻开前同为背，J 没有面，0 的私有面也不能进入主人公策略。④翻开后才分开。截回③两条再次相同。
2. 第一轮末公开学校密谋 2 与失败。J 可留自己的轮末依据，H 只留公开结果。进入第二轮商议时保留该段，talk 关仍允许商议。按[复原补丁](../../lean/Rules/DealRestore.lean)和[装配](../../lean/Rules/Round.lean)点 6 复原并清轮内字段，手牌按 G6 重发，学校旧密谋不叠加。轮内讨论恢复关闭。第二轮末 p=1，不把上次失败带入。
3. 按[F4](../math/foundation/state.md)只在可信边界取截至原选择前的完整步。对照[秘密许可](../../lean/Rules/History.lean)及 Protocol.first、view、groupedView，制作只发 J，观察按席截取。选择组只统计获准的“选择”回执，先投影再删零，单席两次为 [(1),(1)]，同时为 [(2)]。不能从三个单席重组，不将私有组送给公开策略。公开“同时”属于结果消息，另行保留。

## 可运行的局部检查

以下只用合成消息调用[现有展示投影](../../preview/views.py)，测试私信分离、揭示与截回。返回值含分席字典，整包禁止传策略。它没有验证正式引擎产生这些消息的可达性。

```python
from preview.views import public_view, SEATS
c = dict(m="FS", loops=2, days=1)
def message(kind, value, seats):
    return dict(messages=[dict(kind=kind, args=[value], audience=list(seats))])
def run(face):
    rows = [message("手牌", face, ["0"]), message("选择", "甲", ["J"]),
            message("翻开", face, SEATS)]
    before = public_view(c, rows[:2])
    after = public_view(c, rows)
    assert before == public_view(c, rows[:2])
    return before, after
(a, x), (b, y) = run("横")
(d, u), (e, v) = run("竖")
assert a == d and x["J"] == u["J"] == [["选择", "甲"]]
assert x["0"] != u["0"] and b != e and x == y and u == v
print("公开、私有、揭示、截回通过")
```

第 2 组未闭合。尚缺正式整局重放、逐步对照与独立复核。后文仅定义后续验收条件。
