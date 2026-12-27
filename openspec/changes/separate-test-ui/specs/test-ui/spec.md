## ADDED Requirements
### Requirement: 测试 UI 独立
测试 UI SHALL 只采集输入和展示适配层返回的结果，不持有权威对局状态。
#### Scenario: 手动推进
- **WHEN** 在预设对局手动提交选项
- **THEN** 适配层停止提供样例推进并拒绝继续走样例，撤回该步后恢复
#### Scenario: 编辑剧本
- **WHEN** 编剧请求按顺序填入身份
- **THEN** 适配层返回草稿或错误，对局保持不变
#### Scenario: 分席查看
- **WHEN** 主人公请求盘面
- **THEN** 响应仅含公开剧本和本席可见信息
