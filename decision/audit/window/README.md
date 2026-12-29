# 离线复验

根目录用 Python 3.12 运行 python -B -X utf8 decision/audit/window/check.py。先由 [baseline](../special/check.py) 校验清单与正式程序，SHA256 为 931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe。

[断言](check.py)从[原样例](../replay.py)只换抽取和对应提交组，逐边 step 对 expand 日志。每次选择前、抽取前后、96–98、错后 99 及终点比较四席实时与终局截回、独立受众过滤和主人公单席选择组。只用全席消息解析阶段，本人字母只核对通知位，真实域作独立对照。

|抽取|97 独答及正确时 98 独胜|错后 99 普通资格及 111 胜者|
|---|---|---|
|ABC、BAC|2|0、1|
|ACB、BCA|1|0、2|
|CAB、CBA|0|1、2|

十二局、十五对通过。各对公开前缀一致，J 同观，授予后主人公同席同观恰在本人字母相同。不同 C 的原标签无交，去组后六项同序。详见[定义及范围](../../../docs/decision/window.md)。
