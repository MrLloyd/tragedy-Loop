"""手工指定预期，测试进程只收到制作 JSON。根目录为 lean/。"""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile


def card(name, role, origin, back=None):
    return dict(name=name, role=None if not role else dict(front=role, back=back), origin=origin, sources=[])


def day(n, title, event, actor):
    return dict(day=n, title=title, event=event, actor=actor, note="", secret="")


def fixtures():
    with ZipFile("audit/algebra/baseline/locked.zip") as archive:
        fs, bt, plus, mz, mc, hsa, wm, ahr, ll = json.loads(archive.read("lean/tests/configs.json"))
    cases = []

    def add(key, c, error=None, **want):
        cases.append((key, deepcopy(c), error, want))

    for c, n in zip((fs, bt, plus, mz, mc, hsa, wm, ahr, ll), (3, 2, 2, 4, 5, 5, 6, 7, 6)):
        add(c["m"], c, count=n)
    add("F1.范围", dict(fs, special="改规则"), "范围外")
    add("F1.外来字段", dict(fs, program=[]), "范围外")
    add("F1.错类型", dict(fs, loops=True), "冲突 loops")
    add("F1.缺字段", {k: v for k, v in fs.items() if k != "title"}, "缺输入 title")
    add("F2.越域", dict(fs, x=["BTX.R7"], extra={}), "冲突 Y/X")
    add("F2.日历同名异域", dict(fs, calendar=[day(1, "医院事故", "BTX.E2", "医生")]), "冲突 日历")
    add("F2.重复日期", dict(fs, calendar=fs["calendar"] * 2), "冲突 日历")
    add("F2.公开名不符", dict(fs, calendar=[day(1, "假名", "FS.E5", "医生")]), "冲突 日历")
    add("F2.超日", dict(fs, calendar=[day(2, "自杀", "FS.E5", "医生")]), "冲突 日历")
    add("FS.R5.缺数量", dict(fs, extra={}), "缺输入 b")
    add("FS.R5.超量", dict(fs, extra={"b": 2**100}), "冲突 附参")
    b = deepcopy(fs)
    for i, name in enumerate(("班长", "教师"), 1):
        b["roster"].append(card(name, "暴徒", "学校"))
        b["extra"]["b"] = i
        add(f"FS.R5.人数{i}", b, count=3+i)
    b = deepcopy(fs)
    b["roster"].extend([card("手下", "平民", None), card("临时工", "平民", "都市"),
                        card("仙人", "平民", "医院"), card("大人物", "平民", "都市"),
                        card("神灵", "平民", "神社"), card("转校生", "平民", "学校")])
    b["extra"].update(limit=0, territory="学校", loop=2, day=1)
    add("K.附参", b, entities=11)
    add("K.超轮", dict(b, extra=dict(b["extra"], loop=3)), "冲突 附参")
    add("K.超日", dict(b, extra=dict(b["extra"], day=0)), "冲突 附参")
    add("K.领地", dict(b, extra=dict(b["extra"], territory="远方")), "冲突 附参")
    add("K.附参冗余", dict(fs, extra=dict(fs["extra"], copy="班长")), "冲突 附参")
    add("K.手下", dict(fs, roster=fs["roster"]+[card("手下", "平民", "医院")]), "冲突 角色约束")
    add("K.派生", dict(fs, roster=fs["roster"]+[card("临时工？", "平民", "都市")]), "冲突 角色约束")
    add("K.AI", dict(fs, roster=fs["roster"]+[card("AI", "平民", "都市")]), "冲突 角色约束")
    b = deepcopy(plus)
    b["roster"].append(card("模仿犯", None, "都市"))
    b["extra"].update(copy="女学生", t="模仿犯")
    add("BTX+.复制后转换", b, face={"模仿犯": ("因果残片", None), "女学生": ("平民", None)})
    b["extra"]["t"] = "女学生"
    add("BTX+.不复制转换", b, face={"女学生": ("因果残片", None), "模仿犯": ("平民", None)})
    add("BTX+.漏转换", dict(plus, extra={}), "缺输入 t")
    add("BTX+.转换错人", dict(plus, extra={"t": "医生"}), "冲突 附参")
    b = dict(plus, roster=plus["roster"]+[card("局外人", "因果残片", "学校")])
    add("BTX+.局外人", b, "冲突 槽分配")
    b = dict(bt, x=["BTX.R7", "BTX.R8"], roster=bt["roster"]+[card("护士", "亲友", "医院"),card("班长", "亲友", "学校")])
    add("BTX.截顶", b, source=(("传谣人", None), [("BTX.R7", 1), ("BTX.R8", 1)]))
    b["roster"][1]["sources"] = [["BTX.R8",1], ["BTX.R7",1]]
    add("BTX.来源反排", b, count=4)
    b["roster"][1]["sources"] = [["BTX.R7",1]]
    add("BTX.截顶缺贡献", b, "冲突 槽分配")
    b = dict(mz, calendar=[day(1, "任意假名", "MZ.E3", "医生")])
    add("MZ.假名", b)
    b = dict(mz, days=2, calendar=[day(n, "连续杀人", "MZ.E10", "医生") for n in [1,2]])
    add("MZ.连续", b)
    b["calendar"][0] = mz["calendar"][0]
    add("MZ.重复当事人", b, "冲突 日历")
    add("MZ.复制忍者", dict(mz, extra={"copy":"医生"}, roster=mz["roster"]+[card("模仿犯",None,"都市")]), "冲突 角色约束")
    for c, k in [(mc,2), (ahr,1)]:
        b = deepcopy(c)
        b["roster"][k]["sources"] = []
        add(c["m"]+".缺来源", b, "缺输入 槽来源 "+b["roster"][k]["name"])
    add("MC.愚者缺当事", dict(mc, calendar=[]), "冲突 角色约束")
    add("HSA.群众", dict(hsa, calendar=[day(1, "疯狂之夜", "HSA.E7", "医院")]))
    add("HSA.群众误配", dict(hsa, calendar=[day(1, "疯狂之夜", "HSA.E7", "班长")]), "冲突 日历")
    b = dict(wm, x=["WM.R11","WM.R9"], roster=wm["roster"][:3]+[card("情报商", "偏执狂", "都市"),wm["roster"][-1]])
    add("WM.R11.漏替换", b, "缺输入 y2")
    add("WM.R11.替换", dict(b, extra={"y2":"WM.R1"}))
    add("WM.R11.替换自身", dict(b, extra={"y2":"WM.R4"}), "冲突 附参")
    add("AHR.成对", ahr, face={"医生": ("强迫症","关键人物"), "护士": ("关键人物","主谋")})
    b = dict(ahr, calendar=[], roster=ahr["roster"]+[card("模仿犯",None,"都市")], extra={"copy":"医生"})
    add("AHR.复制成对豁免", b, face={"模仿犯": ("强迫症","关键人物")})
    b = dict(ll, x=["LL.R9","LL.R12"], calendar=[], roster=[ll["roster"][1],ll["roster"][2],ll["roster"][5],card("护士","杀手","医院")])
    add("LL.缺追加", b, "缺输入 added")
    add("LL.追加", dict(b, extra={"added":"杀手"}),count=4)
    conflict = deepcopy(b)
    conflict["roster"][1]["sources"] = [["LL.R3",1]]
    add("LL.已有身份", dict(conflict, extra={"added":"主谋"}), "冲突 附参")
    add("LL.商议", dict(ll,talk=1), "冲突 F9")
    return cases


def value(x):
    if "n" in x:
        return x["n"]["v"]
    if "key" in x:
        return x["key"]["value"]
    if "pair" in x:
        return value(x["pair"]["x"]), value(x["pair"]["y"])
    if "many" in x:
        return list(map(value, x["many"]["xs"]))
    if "just" in x:
        return value(x["just"]["x"])
    assert "null" in x


def check():
    cases = fixtures()
    request = "".join(json.dumps(c, ensure_ascii=False)+"\n" for _, c, _, _ in cases)
    proc = subprocess.run(["lake", "env", "lean", "--run", "tests/CastingCheck.lean"],
                          input=request, text=True, encoding="utf8", check=True, stdout=subprocess.PIPE)
    lines = proc.stdout.splitlines()
    assert len(lines) == len(cases), len(lines)
    for (name, c, err, want), row in zip(cases, lines):
        out = json.loads(row)
        if err:
            assert out == {"error":err}, (name, out)
            continue
        assert set(out) == {"ok"}, (name, out)
        data = {k:value(v) for k, v in out["ok"].items()}
        assert data["F1.A"] == [r["name"] for r in c["roster"]], name
        if "face" in want:
            assert want["face"].items() <= dict(data["F2.f₀"]).items(), (name, data)
        if "source" in want:
            assert want["source"] in data["F2.槽"], (name, data)
        if "count" in want:
            assert len(data["F2.槽"]) == want["count"], name
        if "entities" in want:
            assert len(data["F1.C"]) == want["entities"] and "临时工？" in data["F1.C"], name
    print(len(cases), "项制作代入通过，含", sum(err is not None for _, _, err, _ in cases), "项拒绝")


if __name__ == "__main__":
    check()
