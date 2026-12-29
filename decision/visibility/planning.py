"""可信端串行使用。只有 inputs 的字节元组可作为规划输入。"""
from . import Session, SEATS


class PlanningSession(Session):
    def __init__(self, query):
        super().__init__(query)
        self._ticket = self._seat = None

    def close(self):
        """关窗。恢复同一位置也必须重新刷新。"""
        self._ticket = self._seat = self._current = None

    def refresh(self, handle):
        self.close()
        return super().refresh(handle)

    def _eligible(self, snapshot, seat):
        if type(seat) is not str or seat not in SEATS:
            return False
        kind = self.notice(snapshot, seat)
        if kind in ("首队长", "轮初商议", "首题商议"):
            return True
        if kind == "主人公放置" and len(snapshot.inputs[0].task.slots) > 1:
            return True  # 共同规划不要求本人正在放置
        if kind in ("主人公放置", "剧作家放置", "匿名独答"):
            return self.permits(snapshot, seat)
        return False

    def select(self, snapshot, seat):
        """绑定已认证席位。失败的切换也撤销前票。"""
        self._ticket = self._seat = None
        if self._eligible(snapshot, seat):
            self._seat = seat
            self._ticket = object()
        return self._ticket

    def inputs(self, ticket, seat):
        """一次交付全部获准槽，只供可信规划端使用。"""
        if (ticket is not None and ticket is self._ticket
                and type(seat) is str and seat == self._seat
                and self._eligible(self._current, seat)):
            return self._current.payloads
        return None

    def deliver(self, ticket, seat):
        """个人出口仅给公开验收值，不接受调用方计划。"""
        if self.inputs(ticket, seat) is None:
            return None
        task = self._current.inputs[0].task
        return task.kind, task.slots or ("匿名",)

