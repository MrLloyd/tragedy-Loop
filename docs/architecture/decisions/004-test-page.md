# 004　测试界面与引擎分离

2026-12-25，采用。关联 [003](003-forward-kernel.md)。

HTML 需要可离线打开。浏览器主线程负责表单、呈现与输入，消息通过 JSON 进入独立 Worker。preview/adapter.py 只在 Worker 内调用 forward，保留可撤回状态，按受众整理消息。验证样例作为测试输入。引擎不引用 UI、测试台或浏览器接口。

在页面重写规则容易出现语义偏差，启动 Python 服务需要额外步骤。因此用 preview/build.py 将运行环境、独立引擎快照和测试台打入一个文件。代价是约 18 MB 的文件与启动延迟。Worker 隔离执行环境，操作者仍有本机调试权限。
## 测试 UI 的独立目录

关联 [separate-test-ui](../../../openspec/changes/separate-test-ui/proposal.md)。[测试 UI](../../../test-ui/README.md)只保存表单和视图。适配层维护历史、判断样例是否可继续、提供身份填充建议和操作索引。规则合法性由 forward 判定。分席请求遵循 [ADR-005](005-seat-room.md)。

若只移动文件，替换页面时仍要复写身份分配和撤回后的样例判断。采用显式请求和视图字段后，编辑草稿需多一次往返，但两种入口共用同一实现。构建器和主持端负责装配页面，forward 不引用测试目录。
