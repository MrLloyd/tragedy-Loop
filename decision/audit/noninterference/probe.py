"""受限值实验。没有行动、效用或选优。"""
from types import FunctionType

DENIED = ("menu","handle","state","history","private","future","draw","group",
          "step","query","cache","plan","letters","window")
GUESSES = (("0","假设甲"), ("1","假设乙"))


class Tripwire:
    def __getattribute__(self, name):
        raise PermissionError

    def __call__(self, *args, **kwargs):
        raise PermissionError

    __getitem__ = __call__
    __iter__ = __call__
    __bool__ = __call__


def opponent(record):
    # 只能折叠该假设席的分量。另一席的记录不参与。
    seat, rows = record
    return tuple(value for owner, value in rows if owner == seat)


def branches(payload, guesses):
    if type(payload) is not bytes:
        raise TypeError
    # 外层保留原输入作全值对照，内层根本拿不到该值。
    return payload, tuple(simulate((seat, guesses)) for seat, _ in guesses)


def restricted(fn, **allowed):
    env = dict.fromkeys(DENIED, Tripwire())
    env.update(allowed)
    env["__builtins__"] = dict(tuple=tuple, type=type, bytes=bytes, TypeError=TypeError)
    assert not fn.__closure__
    return FunctionType(fn.__code__, env)


simulate = restricted(opponent)
_run = restricted(branches, simulate=simulate)


def checked(payload, authorized):
    """第二参由可信验收端独立重建，不接受分支自报授权。"""
    if type(payload) is not bytes or type(authorized) is not bytes or payload != authorized:
        raise PermissionError
    return _run(payload, GUESSES)


def negatives():
    for name in DENIED:
        for fn in (simulate, _run):
            try:
                fn.__globals__[name]()
            except PermissionError:
                continue
            raise AssertionError("哨兵失效")
    assert checked(b"", b"")[1] == (("假设甲",), ("假设乙",))
    assert simulate(("0", (GUESSES[0], ("1","扰动")))) == ("假设甲",)
    for foreign in (Tripwire(), bytearray(), b'{"future":1}', b'{"messages":[["private",[]]]}'):
        try:
            checked(foreign, b"{}")
        except PermissionError:
            continue
        raise AssertionError("接受了非授权输入")
