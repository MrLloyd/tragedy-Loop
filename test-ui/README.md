# 测试 UI

| 源文件 | 用途 |
|---|---|
| [index.html](index.html) | 共享页面模板、样式、盘面和输入控件，单机模式通过本机 /solo 收发 JSON |
| [editor.js](editor.js) | 编剧表单，收集草稿并展示身份建议与校验错误 |
| [room.js](room.js) | 分席客户端，提交席位请求、刷新并显示返回的本席视图 |

模板需经构建或主持端组装。直接使用根目录的 [单机启动器](../启动测试台.cmd) 或按[分席说明](../preview/分席说明.md)启动。

## 输入与输出

- catalog 读取目录，slots 查询身份数量，draft 提交草稿及 person 或 distribute 操作。返回值只更新表单。使用 form:true 获取服务端提供的控件和候选项，浏览器不分配角色、猜测当事人或生成合法目标。
- start 提交剧本。page 只浏览选项。pick、cards、answer 提交选择、放牌或答案。页面按返回的选项索引、offset 和控件数据提交，显示 error 时不自行推进。
- 离线响应直接包含视图。canDemo 和 canUndo 控制样例与撤回按钮。分席响应由主持端提供 data、me、view 和适用的版本信息。权限检查由主持端执行。

运行代码与验证入口见[架构第 05 节](../docs/architecture/README.md)。程序由 [native.py](../preview/native.py) 启动。页面只提交表单和索引。[adapter.py](../preview/adapter.py) 按原始合法域提交标签，按公开差分和私信受众展示结果，禁止把完整 state 发给浏览器。

页面按 publicAreas 和 characters 渲染位置和生存状态，仅列出实际返回的指示物。LL 整组推理中的日期、字母表、输入席和商议席由 [Lean 只读查询](../preview/status.lean) 提供。能力标签按正式输入索引提交。浏览器不计算授权、结算、角色特性或胜负。

## 维护与验收

从仓库根目录运行，浏览器测试需要 Edge 和 .tools/preview 下的 playwright-core。首次准备测试依赖可用 `npm.cmd ci --prefix .tools/preview`。运行发布包无需 Node。

```powershell
python -B -X utf8 -m unittest discover -q
python -B -X utf8 preview/authoring_check.py
node preview/check.cjs
node preview/check-room.cjs
node preview/check-perspective.cjs
node preview/check-editor.cjs
python -B -X utf8 preview/build.py
```

正式引擎变更后先按 [Lean 说明](../lean/README.md) 构建并复核。将 Lean 工具链加入 PATH，执行 `python -B -X utf8 preview/authoring_export.py` 从同版 F1、F2、推理节点和已验收样例重建目录，再执行以上检查。构建脚本只打包所列运行文件。只读角色查询由 `python -B -X utf8 preview/build_status.py` 构建，使用同一版 `lake build forward` 的对象文件，首次启动及 Lean 变更后均须先构建。

本次实测九个预设共 186 次输入到达终局，各自撤回再走最后一步胜者相同。四席检查覆盖越权、过期版本、隐藏放牌、能力参数返回和 LL 字母隔离。
