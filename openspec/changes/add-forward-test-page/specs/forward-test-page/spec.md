## ADDED Requirements

### Requirement: 本地测试台
页面 SHALL 离线运行正向引擎，展示公共公告和分席输入。

#### Scenario: 剧作家提交
- **WHEN** 剧作家提交合法放置
- **THEN** 按引擎返回的席位请求下一输入，公共栏只展示公共信息

#### Scenario: 制作校验
- **WHEN** 剧作家修改预设并开局
- **THEN** 合法配置进入新局，非法配置保留旧局并提示错误

#### Scenario: 测试预设
- **WHEN** 依次使用九个模组的样例输入
- **THEN** 每个预设均能显示终局胜者