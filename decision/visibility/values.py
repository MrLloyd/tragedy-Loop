"""策略侧只有不可变值。无引擎、会话、回查或投递接口。"""
from dataclasses import dataclass
import json

H = ("0", "1", "2")
SEATS = ("J", *H)
VERSION = "931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe"


@dataclass(frozen=True, slots=True)
class View:
    initial: bytes
    messages: tuple
    groups: tuple = ()
    actions: tuple = ()


@dataclass(frozen=True, slots=True)
class Task:
    kind: str
    slots: tuple
    actor: str | None = None


@dataclass(frozen=True, slots=True)
class Input:
    scope: str
    view: View
    task: Task
    # 固定规则、投影、策略版本、预算和种子。此阶段无随机消耗。
    settings: tuple = (VERSION,
                       "投影1", "输入1", "无分布", 0, 0)

    def encode(self):
        """纯值边界。接收者只得到独立的 JSON 字节串。"""
        return json.dumps({
            "scope": self.scope, "settings": self.settings,
            "task": [self.task.kind, self.task.slots, self.task.actor],
            "initial": json.loads(self.view.initial),
            "messages": self.view.messages, "groups": self.view.groups,
            "actions": [(n, json.loads(arg)) for n, arg in self.view.actions],
        }, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()


def public_task(public):
    """只读全席列，解析 F4 差分。只开放可公开定位的窗口。"""
    initial = json.loads(public.initial)
    phase = leader = None
    later = False
    placed = []
    eligible = ()
    for kind, args in public.messages:
        if kind == "资格":
            eligible = args
        if kind != "盘面":
            continue
        row = []
        for item in args:
            if item != ";":
                row.append(item)
                continue
            match row:
                case ["阶段", "=", stage]:
                    phase = stage
                    if stage == "3":
                        placed.clear()
                case ["队长", "=", seat]:
                    leader = seat
                case ["轮", "=", _]:
                    later = True
                case ["放置", seat, _, "=", "背"] if seat in H:
                    placed.append(seat)
            row = []
        if row:
            raise ValueError("盘面行不完整")
    if not public.messages:
        return Task("首队长", H)
    if phase == "商议" and initial["d"] == 1:
        return Task("后轮待核" if later else "轮初商议", H)
    if phase == "2":
        return Task("剧作家放置", ("J",), "J")
    if phase == "3" and leader in H:
        index = H.index(leader)
        order = H[index:] + H[:index]
        if len(placed) < 3 and tuple(placed) == order[:len(placed)]:
            actor = order[len(placed)]
            return Task("主人公放置", H if initial["talk"] else (actor,), actor)
    if phase == "C推理" and initial["m"] == "LL":
        return Task("匿名独答", ())
    if phase == "答题" and eligible and public.messages[-1][0] == "复原":
        if all(s in H for s in eligible) and len(set(eligible)) == len(eligible):
            return Task("首题商议", eligible)
    return None
