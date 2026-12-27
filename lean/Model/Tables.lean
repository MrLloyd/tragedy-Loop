import Model.Types

-- 离线提取自锁定常量，变更须复核原字段。
namespace Forward.Tables

def entry1 : Character := ⟨"0498327fae0d3e3b", "女学生", ["学校"], [], ["学生", "少女"], some 3, [(2, false)]⟩ -- K.女学生
def entry2 : Character := ⟨"04ec0d810cd9675c", "教主", ["神社"], [], ["成人", "女性"], some 3, [(3, false), (4, true)]⟩ -- K.教主
def entry3 : Character := ⟨"0edd1d147d165672", "局外人", ["学校"], [], ["学生", "少年"], some 3, [(3, false)]⟩ -- K.局外人
def entry4 : Character := ⟨"0f855b184b6be0c8", "小女孩", ["学校"], ["神社", "都市", "医院"], ["学生", "少女"], some 1, [(1, false), (3, true)]⟩ -- K.小女孩
def entry5 : Character := ⟨"1a4ec21b9d7bb05f", "大人物", ["都市"], [], ["成人", "男性"], some 4, [(5, true)]⟩ -- K.大人物
def entry6 : Character := ⟨"2331171e392551ca", "住院患者", ["医院"], ["学校", "都市", "神社"], ["少年"], some 2, []⟩ -- K.住院患者
def entry7 : Character := ⟨"29ba9a9c7f2a5de1", "转校生", ["学校"], [], ["学生", "少女"], some 2, [(2, false)]⟩ -- K.转校生
def entry8 : Character := ⟨"2ed9391cac88f2b8", "妹妹", ["神社"], [], ["少女", "妹妹"], some 3, [(5, false)]⟩ -- K.妹妹
def entry9 : Character := ⟨"3d351a51a30289ee", "护士", ["医院"], [], ["成人", "女性"], some 3, [(2, false)]⟩ -- K.护士
def entry10 : Character := ⟨"3f42477befd228cc", "御神木", ["神社"], ["学校", "都市", "医院"], ["植物"], some 4, []⟩ -- K.御神木
def entry11 : Character := ⟨"41c9f4988cb593f5", "情报商", ["都市"], [], ["女性", "成人"], some 3, [(5, true)]⟩ -- K.情报商
def entry12 : Character := ⟨"65616fb9bc763887", "临时工？", ["都市"], [], ["少女"], some 3, [(3, true)]⟩ -- K.临时工？
def entry13 : Character := ⟨"6bcb295b44e53184", "AI", ["都市"], ["神社", "医院", "学校"], ["造物"], some 4, [(3, true)]⟩ -- K.AI
def entry14 : Character := ⟨"6ede728967268773", "UP主", ["远方"], [], ["男性", "学生"], some 2, [(3, false)]⟩ -- K.UP主
def entry15 : Character := ⟨"6f0578791db17b8c", "偶像", ["都市"], [], ["学生", "少女"], some 2, [(3, false), (4, false)]⟩ -- K.偶像
def entry16 : Character := ⟨"77b779d8ce1c4d20", "鉴别员", ["都市"], [], ["成人", "男性"], some 3, [(2, true), (5, true)]⟩ -- K.鉴别员
def entry17 : Character := ⟨"91ce8e3332c20b48", "临时工", ["都市"], [], ["成人", "男性"], some 1, []⟩ -- K.临时工
def entry18 : Character := ⟨"967cc8bdcbd3f0c9", "媒体人", ["都市"], [], ["成人", "男性"], some 2, [(2, false), (2, false)]⟩ -- K.媒体人
def entry19 : Character := ⟨"96847c4f07faea8f", "仙人", ["神社", "医院"], [], ["成人", "男性"], none, [(5, true)]⟩ -- K.仙人
def entry20 : Character := ⟨"9a94e2aba290319f", "军人", ["医院"], [], ["男性", "成人"], some 3, [(2, true), (5, true)]⟩ -- K.军人
def entry21 : Character := ⟨"a43b6f1d6f19cac0", "医生", ["医院"], [], ["成人", "男性"], some 2, [(2, false), (3, false)]⟩ -- K.医生
def entry22 : Character := ⟨"a5fca13bda0eb9d9", "刑警", ["都市"], [], ["男性", "成人"], some 3, [(4, true), (5, true)]⟩ -- K.刑警
def entry23 : Character := ⟨"a7d0d9f7d8223e20", "巫女", ["神社"], ["都市"], ["学生", "少女"], some 2, [(3, false), (5, true)]⟩ -- K.巫女
def entry24 : Character := ⟨"aa683412aea33245", "班长", ["学校"], [], ["学生", "少女"], some 2, [(2, false)]⟩ -- K.班长
def entry25 : Character := ⟨"b48749824ce70ed9", "手下", [], [], ["成人", "男性"], some 1, [(3, false)]⟩ -- K.手下
def entry26 : Character := ⟨"b824293e4a0ce969", "模仿犯", ["都市"], [], ["学生", "少年"], some 2, [(3, false)]⟩ -- K.模仿犯
def entry27 : Character := ⟨"b86d7b604593e663", "神灵", ["神社"], [], ["男性", "女性"], some 3, [(3, true), (5, false)]⟩ -- K.神灵
def entry28 : Character := ⟨"bd9f5e4dd428366b", "幻想", ["神社"], [], ["虚构", "女性"], some 3, [(3, true), (4, false)]⟩ -- K.幻想
def entry29 : Character := ⟨"beafedec55cfc735", "黑猫", ["神社"], [], ["动物"], some 0, []⟩ -- K.黑猫
def entry30 : Character := ⟨"c2f23a768f77fc42", "上位存在", ["神社"], [], ["少女"], some 2, [(3, true)]⟩ -- K.上位存在
def entry31 : Character := ⟨"cc1ae91a23ef53af", "大小姐", ["学校"], [], ["学生", "少女"], some 1, [(3, false)]⟩ -- K.大小姐
def entry32 : Character := ⟨"cf69a54ae9e2cbde", "异界人", ["神社"], ["医院"], ["学生", "少女"], some 2, [(4, true), (5, true)]⟩ -- K.异界人
def entry33 : Character := ⟨"e17686c361a8dc2b", "学者", ["医院"], [], ["男性", "成人"], some 2, [(3, false)]⟩ -- K.学者
def entry34 : Character := ⟨"e1e208328e55db62", "男学生", ["学校"], [], ["学生", "少年"], some 2, [(2, false)]⟩ -- K.男学生
def entry35 : Character := ⟨"e590494969ec7284", "职员", ["都市"], ["学校"], ["男性", "成人"], some 2, [(3, false)]⟩ -- K.职员
def entry36 : Character := ⟨"f0a4a45e50cd59c2", "教师", ["学校"], [], ["女性", "成人"], some 2, [(3, false), (4, true)]⟩ -- K.教师
def entry37 : Character := ⟨"ff7a5b572d8e564f", "从者", ["学校", "都市"], [], ["成人", "女性"], some 3, [(4, true)]⟩ -- K.从者
def entry38 : Rule := ⟨"FS.R1", "1f8cc331344933ed", true, "复仇的火种", [(⟨"主谋", none⟩, 1)]⟩ -- FS.R1
def entry39 : Rule := ⟨"FS.R2", "4cc469da25752c53", true, "守护此地", [(⟨"关键人物", none⟩, 1), (⟨"邪教徒", none⟩, 1)]⟩ -- FS.R2
def entry40 : Rule := ⟨"FS.R3", "4ccfefbd4e7a33e6", true, "谋杀计划", [(⟨"关键人物", none⟩, 1), (⟨"杀手", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- FS.R3
def entry41 : Rule := ⟨"FS.R4", "0b496a30dc97c633", false, "开膛者的魔影", [(⟨"传谣人", none⟩, 1), (⟨"杀人狂", none⟩, 1)]⟩ -- FS.R4
def entry42 : Rule := ⟨"FS.R5", "4c4962bd490123e1", false, "最黑暗的剧本", [(⟨"传谣人", none⟩, 1), (⟨"暴徒", none⟩, 2), (⟨"亲友", none⟩, 1)]⟩ -- FS.R5
def entry43 : Rule := ⟨"FS.R6", "8ff617a0561ece90", false, "流言四起", [(⟨"传谣人", none⟩, 1)]⟩ -- FS.R6
def entry44 : Identity := ⟨"FS.I1", "c6319a0ee0d7bd24", "主谋", none, ["无视友好"]⟩ -- FS.I1
def entry45 : Identity := ⟨"FS.I2", "9ecec918665d0a52", "亲友", some 2, []⟩ -- FS.I2
def entry46 : Identity := ⟨"FS.I3", "f16898d92f630937", "传谣人", some 1, []⟩ -- FS.I3
def entry47 : Identity := ⟨"FS.I4", "6c08652dd90fb178", "关键人物", none, []⟩ -- FS.I4
def entry48 : Identity := ⟨"FS.I5", "7024076fc96e0d67", "暴徒", none, ["无视友好"]⟩ -- FS.I5
def entry49 : Identity := ⟨"FS.I6", "d19696a77038945c", "杀人狂", none, []⟩ -- FS.I6
def entry50 : Identity := ⟨"FS.I7", "296d30313dbefc81", "杀手", none, ["无视友好"]⟩ -- FS.I7
def entry51 : Identity := ⟨"FS.I8", "3bf992a5c24af1cf", "邪教徒", none, ["必定无视友好"]⟩ -- FS.I8
def entry52 : Incident := ⟨"FS.E1", "1473b245cbff67ed", .«不安扩散»⟩ -- FS.E1
def entry53 : Incident := ⟨"FS.E2", "af069c3bf2314730", .«医院事故»⟩ -- FS.E2
def entry54 : Incident := ⟨"FS.E3", "70aa0732e00330dc", .«失踪»⟩ -- FS.E3
def entry55 : Incident := ⟨"FS.E4", "4cfb82cf5d3cab39", .«散播»⟩ -- FS.E4
def entry56 : Incident := ⟨"FS.E5", "6853b746c3aeac18", .«自杀»⟩ -- FS.E5
def entry57 : Incident := ⟨"FS.E6", "f8137730190bf2bb", .«谋杀»⟩ -- FS.E6
def entry58 : Incident := ⟨"FS.E7", "d4a0549ba1902ffe", .«远距离杀人»⟩ -- FS.E7
def entry59 : Rule := ⟨"BTX.R1", "f5311165dde3b452", true, "和我签订契约吧！", [(⟨"关键人物", none⟩, 1)]⟩ -- BTX.R1
def entry60 : Rule := ⟨"BTX.R2", "6f8edd5a6f96688b", true, "巨大定时炸弹X", [(⟨"魔女", none⟩, 1)]⟩ -- BTX.R2
def entry61 : Rule := ⟨"BTX.R3", "2771159334630d3b", true, "改变未来", [(⟨"邪教徒", none⟩, 1), (⟨"时间旅者", none⟩, 1)]⟩ -- BTX.R3
def entry62 : Rule := ⟨"BTX.R4", "13deb6e5725d7cbf", true, "被封印的邪灵", [(⟨"主谋", none⟩, 1), (⟨"邪教徒", none⟩, 1)]⟩ -- BTX.R4
def entry63 : Rule := ⟨"BTX.R5", "136dd14d0de11e0f", true, "谋杀计划", [(⟨"关键人物", none⟩, 1), (⟨"杀手", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- BTX.R5
def entry64 : Rule := ⟨"BTX.R6", "9d51f3526f0e04db", false, "因果线", []⟩ -- BTX.R6
def entry65 : Rule := ⟨"BTX.R7", "cdf29a749f513669", false, "好友圈", [(⟨"亲友", none⟩, 2), (⟨"传谣人", none⟩, 1)]⟩ -- BTX.R7
def entry66 : Rule := ⟨"BTX.R8", "081aa327f8b5d970", false, "妄想扩大病毒", [(⟨"传谣人", none⟩, 1)]⟩ -- BTX.R8
def entry67 : Rule := ⟨"BTX.R9", "2ec6053237385cf9", false, "恋爱风景线", [(⟨"心上人", none⟩, 1), (⟨"求爱者", none⟩, 1)]⟩ -- BTX.R9
def entry68 : Rule := ⟨"BTX.R10", "e8b229f97a02039a", false, "未知因子Χ", [(⟨"不安定因子", none⟩, 1)]⟩ -- BTX.R10
def entry69 : Rule := ⟨"BTX.R11", "5dfad689bca7fed4", false, "流言四起", [(⟨"传谣人", none⟩, 1)]⟩ -- BTX.R11
def entry70 : Rule := ⟨"BTX.R12", "6024eb416ca1ad89", false, "潜伏的杀人狂", [(⟨"亲友", none⟩, 1), (⟨"杀人狂", none⟩, 1)]⟩ -- BTX.R12
def entry71 : Identity := ⟨"BTX.I1", "f3453478ef863e73", "不安定因子", none, ["无视友好"]⟩ -- BTX.I1
def entry72 : Identity := ⟨"BTX.I2", "9476024c27bf57f6", "主谋", none, ["无视友好"]⟩ -- BTX.I2
def entry73 : Identity := ⟨"BTX.I3", "cf76a8767153fd13", "亲友", some 2, []⟩ -- BTX.I3
def entry74 : Identity := ⟨"BTX.I4", "27cc906490dd3178", "传谣人", some 1, []⟩ -- BTX.I4
def entry75 : Identity := ⟨"BTX.I5", "f1c5656abe730cbb", "关键人物", none, []⟩ -- BTX.I5
def entry76 : Identity := ⟨"BTX.I6", "074458611582a4ff", "心上人", none, []⟩ -- BTX.I6
def entry77 : Identity := ⟨"BTX.I7", "34ab981ff12c746a", "时间旅者", none, ["不死"]⟩ -- BTX.I7
def entry78 : Identity := ⟨"BTX.I8", "fb09f2ef11754876", "杀人狂", none, []⟩ -- BTX.I8
def entry79 : Identity := ⟨"BTX.I9", "b942a9c5a836090e", "杀手", none, ["无视友好"]⟩ -- BTX.I9
def entry80 : Identity := ⟨"BTX.I10", "1337573434379ef9", "求爱者", none, []⟩ -- BTX.I10
def entry81 : Identity := ⟨"BTX.I11", "d68399117069fd1c", "邪教徒", none, ["必定无视友好"]⟩ -- BTX.I11
def entry82 : Identity := ⟨"BTX.I12", "e5a629e8624e1bb4", "魔女", none, ["必定无视友好"]⟩ -- BTX.I12
def entry83 : Incident := ⟨"BTX.E1", "72ab7658e70f3652", .«不安扩散»⟩ -- BTX.E1
def entry84 : Incident := ⟨"BTX.E2", "62be423c7130d75f", .«医院事故»⟩ -- BTX.E2
def entry85 : Incident := ⟨"BTX.E3", "9878a9b77a58791d", .«失踪»⟩ -- BTX.E3
def entry86 : Incident := ⟨"BTX.E4", "831c2100a39d727b", .«散播»⟩ -- BTX.E4
def entry87 : Incident := ⟨"BTX.E5", "2c8e02c971cdc513", .«自杀»⟩ -- BTX.E5
def entry88 : Incident := ⟨"BTX.E6", "ff147a9704d53ca6", .«蝴蝶效应»⟩ -- BTX.E6
def entry89 : Incident := ⟨"BTX.E7", "d8b502473732b504", .«谋杀»⟩ -- BTX.E7
def entry90 : Incident := ⟨"BTX.E8", "77c898b85bb3890a", .«远距离杀人»⟩ -- BTX.E8
def entry91 : Incident := ⟨"BTX.E9", "ecc3824a2e25ff40", .«邪气污染»⟩ -- BTX.E9
def entry92 : Rule := ⟨"BTX+.R1", "e038ac0d23455068", true, "和我签订契约吧！", [(⟨"关键人物", none⟩, 1)]⟩ -- BTX+.R1
def entry93 : Rule := ⟨"BTX+.R2", "a391d5cc115fc6d0", true, "巨大定时炸弹X", [(⟨"魔女", none⟩, 1)]⟩ -- BTX+.R2
def entry94 : Rule := ⟨"BTX+.R3", "e4a0cd0aa63564f7", true, "改变未来", [(⟨"邪教徒", none⟩, 1), (⟨"时间旅者", none⟩, 1)]⟩ -- BTX+.R3
def entry95 : Rule := ⟨"BTX+.R4", "4fc1ee2ae6e0bc6e", true, "被封印的邪灵", [(⟨"主谋", none⟩, 1), (⟨"邪教徒", none⟩, 1)]⟩ -- BTX+.R4
def entry96 : Rule := ⟨"BTX+.R5", "da7d1a7118b09ed0", true, "谋杀计划", [(⟨"关键人物", none⟩, 1), (⟨"杀手", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- BTX+.R5
def entry97 : Rule := ⟨"BTX+.R6", "adf6481d28708fc1", false, "因果线", []⟩ -- BTX+.R6
def entry98 : Rule := ⟨"BTX+.R7", "90440298bbfe3e21", false, "好友圈", [(⟨"亲友", none⟩, 2), (⟨"传谣人", none⟩, 1)]⟩ -- BTX+.R7
def entry99 : Rule := ⟨"BTX+.R8", "de77c1ff90d2fa65", false, "妄想扩大病毒", [(⟨"传谣人", none⟩, 1)]⟩ -- BTX+.R8
def entry100 : Rule := ⟨"BTX+.R9", "80bdcbdda04cf9e2", false, "恋爱风景线", [(⟨"心上人", none⟩, 1), (⟨"求爱者", none⟩, 1)]⟩ -- BTX+.R9
def entry101 : Rule := ⟨"BTX+.R10", "d5c393471abeb236", false, "未知因子Χ", [(⟨"不安定因子", none⟩, 1)]⟩ -- BTX+.R10
def entry102 : Rule := ⟨"BTX+.R11", "4a49fba00763a8a2", false, "流言四起", [(⟨"传谣人", none⟩, 1)]⟩ -- BTX+.R11
def entry103 : Rule := ⟨"BTX+.R12", "daa43e78c1a95227", false, "潜伏的杀人狂", [(⟨"亲友", none⟩, 1), (⟨"杀人狂", none⟩, 1)]⟩ -- BTX+.R12
def entry104 : Rule := ⟨"BTX+.R13", "f0c01c3f2c727c84", false, "超越世界线", [(⟨"传谣人", none⟩, 1)]⟩ -- BTX+.R13
def entry105 : Identity := ⟨"BTX+.I1", "ab1a47c1d35dd210", "不安定因子", none, ["无视友好"]⟩ -- BTX+.I1
def entry106 : Identity := ⟨"BTX+.I2", "10087deae6274724", "主谋", none, ["无视友好"]⟩ -- BTX+.I2
def entry107 : Identity := ⟨"BTX+.I3", "23e5b9bdb2ad9a73", "亲友", some 2, []⟩ -- BTX+.I3
def entry108 : Identity := ⟨"BTX+.I4", "34e4215b6c09cfc2", "传谣人", some 1, []⟩ -- BTX+.I4
def entry109 : Identity := ⟨"BTX+.I5", "b21541202f90487d", "关键人物", none, []⟩ -- BTX+.I5
def entry110 : Identity := ⟨"BTX+.I6", "4b7f3ee2d44d796b", "因果残片", none, []⟩ -- BTX+.I6
def entry111 : Identity := ⟨"BTX+.I7", "c8545438a1288946", "心上人", none, []⟩ -- BTX+.I7
def entry112 : Identity := ⟨"BTX+.I8", "774ead0e5d138a56", "时间旅者", none, ["不死"]⟩ -- BTX+.I8
def entry113 : Identity := ⟨"BTX+.I9", "6e1b95b7f3a349e5", "杀人狂", none, []⟩ -- BTX+.I9
def entry114 : Identity := ⟨"BTX+.I10", "3d7bcae187f83e7a", "杀手", none, ["无视友好"]⟩ -- BTX+.I10
def entry115 : Identity := ⟨"BTX+.I11", "dc1f1c12d7f47358", "求爱者", none, []⟩ -- BTX+.I11
def entry116 : Identity := ⟨"BTX+.I12", "95eb49fdfbe8cfab", "邪教徒", none, ["必定无视友好"]⟩ -- BTX+.I12
def entry117 : Identity := ⟨"BTX+.I13", "cf7c2938ddfb7cff", "魔女", none, ["必定无视友好"]⟩ -- BTX+.I13
def entry118 : Incident := ⟨"BTX+.E1", "d07826342d95e217", .«不安扩散»⟩ -- BTX+.E1
def entry119 : Incident := ⟨"BTX+.E2", "dec2d2c1dd0b0810", .«医院事故»⟩ -- BTX+.E2
def entry120 : Incident := ⟨"BTX+.E3", "821d092bfff09c7a", .«失踪»⟩ -- BTX+.E3
def entry121 : Incident := ⟨"BTX+.E4", "2f7aa848dae6c6b5", .«希望之光»⟩ -- BTX+.E4
def entry122 : Incident := ⟨"BTX+.E5", "3d8c50280bfaa76a", .«散播»⟩ -- BTX+.E5
def entry123 : Incident := ⟨"BTX+.E6", "9221c1d440afd0a9", .«绝望之暗»⟩ -- BTX+.E6
def entry124 : Incident := ⟨"BTX+.E7", "1c068a5c658eeec9", .«自杀»⟩ -- BTX+.E7
def entry125 : Incident := ⟨"BTX+.E8", "50f106f8cf855673", .«蝴蝶效应»⟩ -- BTX+.E8
def entry126 : Incident := ⟨"BTX+.E9", "3456cf85502d79f2", .«谋杀»⟩ -- BTX+.E9
def entry127 : Incident := ⟨"BTX+.E10", "091df516f4a24856", .«远距离杀人»⟩ -- BTX+.E10
def entry128 : Incident := ⟨"BTX+.E11", "6a57765b6eaeaa35", .«邪气污染»⟩ -- BTX+.E11
def entry129 : Rule := ⟨"MZ.R1", "85cd4ae0cb50a43c", true, "因果之绊", [(⟨"亲友", none⟩, 1), (⟨"杀人狂", none⟩, 1), (⟨"传谣人", none⟩, 1)]⟩ -- MZ.R1
def entry130 : Rule := ⟨"MZ.R2", "23681dbbc0d74bd0", true, "男子汉的战争", [(⟨"忍者", none⟩, 1)]⟩ -- MZ.R2
def entry131 : Rule := ⟨"MZ.R3", "3be1e81e541b5b1b", true, "绝密报告", [(⟨"关键人物", none⟩, 1), (⟨"主谋", none⟩, 1), (⟨"传谣人", none⟩, 1)]⟩ -- MZ.R3
def entry132 : Rule := ⟨"MZ.R4", "661137ca12ebb1cd", true, "被封印的邪灵", [(⟨"主谋", none⟩, 1), (⟨"邪教徒", none⟩, 1)]⟩ -- MZ.R4
def entry133 : Rule := ⟨"MZ.R5", "703a9895df30f6ad", true, "魔爪渐进", [(⟨"关键人物", none⟩, 1), (⟨"邪教徒", none⟩, 1), (⟨"忍者", none⟩, 1)]⟩ -- MZ.R5
def entry134 : Rule := ⟨"MZ.R6", "a12a1f7465e825a4", false, "X异因子", [(⟨"不安定因子", none⟩, 1)]⟩ -- MZ.R6
def entry135 : Rule := ⟨"MZ.R7", "b201907adcd47321", false, "心无灵犀", [(⟨"传谣人", none⟩, 1), (⟨"魔术师", none⟩, 1)]⟩ -- MZ.R7
def entry136 : Rule := ⟨"MZ.R8", "6de4ab965e4cb4e8", false, "死亡真人秀", [(⟨"魔术师", none⟩, 1), (⟨"永生者", none⟩, 1)]⟩ -- MZ.R8
def entry137 : Rule := ⟨"MZ.R9", "ec0c0533bdb22562", false, "灭亡讴歌", [(⟨"预言家", none⟩, 1)]⟩ -- MZ.R9
def entry138 : Rule := ⟨"MZ.R10", "e3393d15260b35a7", false, "爱与恨的螺旋", [(⟨"亲友", none⟩, 1), (⟨"强迫症", none⟩, 1)]⟩ -- MZ.R10
def entry139 : Rule := ⟨"MZ.R11", "0e3ba4b6e83f9b3d", false, "诸神之骰", [(⟨"杀人狂", none⟩, 1), (⟨"强迫症", none⟩, 1)]⟩ -- MZ.R11
def entry140 : Rule := ⟨"MZ.R12", "237a82081dc7f5f1", false, "魔女的茶会", [(⟨"亲友", none⟩, 1), (⟨"传谣人", none⟩, 1), (⟨"魔女", none⟩, 2)]⟩ -- MZ.R12
def entry141 : Identity := ⟨"MZ.I1", "64d1375d51cbb697", "不安定因子", none, ["无视友好"]⟩ -- MZ.I1
def entry142 : Identity := ⟨"MZ.I2", "1f8f91e561eb9c40", "主谋", none, ["无视友好"]⟩ -- MZ.I2
def entry143 : Identity := ⟨"MZ.I3", "2bb016fc92495227", "亲友", some 2, []⟩ -- MZ.I3
def entry144 : Identity := ⟨"MZ.I4", "bf47ab9db31f15ff", "传谣人", some 1, []⟩ -- MZ.I4
def entry145 : Identity := ⟨"MZ.I5", "15d9a431cc0f9f8d", "关键人物", none, []⟩ -- MZ.I5
def entry146 : Identity := ⟨"MZ.I6", "1ebad096c49899d7", "强迫症", none, ["必定无视友好"]⟩ -- MZ.I6
def entry147 : Identity := ⟨"MZ.I7", "5d99af9d402eb707", "忍者", none, ["无视友好"]⟩ -- MZ.I7
def entry148 : Identity := ⟨"MZ.I8", "ebfe2f019746c886", "杀人狂", none, []⟩ -- MZ.I8
def entry149 : Identity := ⟨"MZ.I9", "6659cc9fa7c65670", "永生者", none, ["不死"]⟩ -- MZ.I9
def entry150 : Identity := ⟨"MZ.I10", "37c888fa1091c6f1", "邪教徒", none, ["必定无视友好"]⟩ -- MZ.I10
def entry151 : Identity := ⟨"MZ.I11", "15bc81986082afe6", "预言家", none, []⟩ -- MZ.I11
def entry152 : Identity := ⟨"MZ.I12", "c6580ef3496aa105", "魔女", none, ["必定无视友好"]⟩ -- MZ.I12
def entry153 : Identity := ⟨"MZ.I13", "1e2949df8189f730", "魔术师", none, []⟩ -- MZ.I13
def entry154 : Incident := ⟨"MZ.E1", "1a35e61dc0de21c9", .«不安扩散»⟩ -- MZ.E1
def entry155 : Incident := ⟨"MZ.E2", "e5081a27c6910110", .«伪装自杀»⟩ -- MZ.E2
def entry156 : Incident := ⟨"MZ.E3", "5b5a4b8cdb15bad6", .«伪造事件»⟩ -- MZ.E3
def entry157 : Incident := ⟨"MZ.E4", "d74f5036f197f4ed", .«医院事故»⟩ -- MZ.E4
def entry158 : Incident := ⟨"MZ.E5", "e87d0f4a6ecb46d8", .«失踪»⟩ -- MZ.E5
def entry159 : Incident := ⟨"MZ.E6", "5bb8040ce316b341", .«暴乱»⟩ -- MZ.E6
def entry160 : Incident := ⟨"MZ.E7", "530d9ad9c664dfff", .«破局»⟩ -- MZ.E7
def entry161 : Incident := ⟨"MZ.E8", "5d905dffe3efb4e4", .«自杀»⟩ -- MZ.E8
def entry162 : Incident := ⟨"MZ.E9", "3d6f943081f83f1c", .«自白»⟩ -- MZ.E9
def entry163 : Incident := ⟨"MZ.E10", "179eec1a5f227f3e", .«连续杀人»⟩ -- MZ.E10
def entry164 : Incident := ⟨"MZ.E11", "87585683d033f2fe", .«阴谋活动»⟩ -- MZ.E11
def entry165 : Rule := ⟨"MC.R1", "722a764ccc6daf5d", true, "事件交织的罗网", [(⟨"愚者", none⟩, 1), (⟨"传谣人", none⟩, 1)]⟩ -- MC.R1
def entry166 : Rule := ⟨"MC.R2", "01f4d7846771ef33", true, "命悬一线的计划", [(⟨"杀手", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- MC.R2
def entry167 : Rule := ⟨"MC.R3", "ced481ab39b4921d", true, "士的宁毒液", [(⟨"关键人物", none⟩, 1), (⟨"投毒者", none⟩, 1), (⟨"愚者", none⟩, 1)]⟩ -- MC.R3
def entry168 : Rule := ⟨"MC.R4", "20b58d97912e0968", true, "谋杀计划", [(⟨"关键人物", none⟩, 1), (⟨"杀手", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- MC.R4
def entry169 : Rule := ⟨"MC.R5", "0d050097fcfe40b4", true, "黑暗学园", [(⟨"主谋", none⟩, 1)]⟩ -- MC.R5
def entry170 : Rule := ⟨"MC.R6", "138d8af3ee79f9e4", false, "双子的诡计", [(⟨"偏执狂", none⟩, 1), (⟨"双胞胎", none⟩, 1)]⟩ -- MC.R6
def entry171 : Rule := ⟨"MC.R7", "6bc8b8f8f8d68b6c", false, "愚者之舞", [(⟨"愚者", none⟩, 1), (⟨"亲友", none⟩, 1)]⟩ -- MC.R7
def entry172 : Rule := ⟨"MC.R8", "354006b3ab37f6b0", false, "我是名侦探", [(⟨"传谣人", none⟩, 1), (⟨"亲友", none⟩, 1), (⟨"侦探", none⟩, 1)]⟩ -- MC.R8
def entry173 : Rule := ⟨"MC.R9", "014a877a1ac1217e", false, "潜伏的杀人狂", [(⟨"亲友", none⟩, 1), (⟨"杀人狂", none⟩, 1)]⟩ -- MC.R9
def entry174 : Rule := ⟨"MC.R10", "700a32b3b21832f7", false, "火药的味道", [(⟨"杀人狂", none⟩, 1)]⟩ -- MC.R10
def entry175 : Rule := ⟨"MC.R11", "f9dd150b8ea33b9d", false, "绝对意志", [(⟨"强迫症", none⟩, 1)]⟩ -- MC.R11
def entry176 : Rule := ⟨"MC.R12", "ece7809e263a8dd8", false, "隔离病房惊魂记", [(⟨"传谣人", none⟩, 1), (⟨"偏执狂", none⟩, 1), (⟨"心理医生", none⟩, 1)]⟩ -- MC.R12
def entry177 : Identity := ⟨"MC.I1", "595eafa47fe372da", "主谋", none, ["无视友好"]⟩ -- MC.I1
def entry178 : Identity := ⟨"MC.I2", "33bd6eea0ce2e53e", "亲友", some 2, []⟩ -- MC.I2
def entry179 : Identity := ⟨"MC.I3", "4db060551bc05f62", "传谣人", some 1, []⟩ -- MC.I3
def entry180 : Identity := ⟨"MC.I4", "bc7692b7337b7e19", "侦探", none, ["不死"]⟩ -- MC.I4
def entry181 : Identity := ⟨"MC.I5", "e618ff4cac7aa2ca", "偏执狂", none, ["必定无视友好"]⟩ -- MC.I5
def entry182 : Identity := ⟨"MC.I6", "15b00563ea9ae894", "关键人物", none, []⟩ -- MC.I6
def entry183 : Identity := ⟨"MC.I7", "ab1877d31b33fa8e", "双胞胎", none, []⟩ -- MC.I7
def entry184 : Identity := ⟨"MC.I8", "c1b018cb45a6b76b", "强迫症", none, ["必定无视友好"]⟩ -- MC.I8
def entry185 : Identity := ⟨"MC.I9", "f3bd5f8708b97bff", "心理医生", none, []⟩ -- MC.I9
def entry186 : Identity := ⟨"MC.I10", "0e9089dadbdd7c93", "愚者", some 1, []⟩ -- MC.I10
def entry187 : Identity := ⟨"MC.I11", "c5a635931e04ebaf", "投毒者", none, ["无视友好"]⟩ -- MC.I11
def entry188 : Identity := ⟨"MC.I12", "d2c0d777872bb9fa", "杀人狂", none, []⟩ -- MC.I12
def entry189 : Identity := ⟨"MC.I13", "66374b7483d4bdef", "杀手", none, ["无视友好"]⟩ -- MC.I13
def entry190 : Incident := ⟨"MC.E1", "96d7c5504747f617", .«不安扩散»⟩ -- MC.E1
def entry191 : Incident := ⟨"MC.E2", "7b851b59a0d20c82", .«伪装自杀»⟩ -- MC.E2
def entry192 : Incident := ⟨"MC.E3", "31c8a9f2f319990c", .«前兆»⟩ -- MC.E3
def entry193 : Incident := ⟨"MC.E4", "e1f440ad5c47275f", .«医院事故»⟩ -- MC.E4
def entry194 : Incident := ⟨"MC.E5", "af0d02a742d2b45b", .«可疑信件»⟩ -- MC.E5
def entry195 : Incident := ⟨"MC.E6", "078920f0c35260d2", .«封锁»⟩ -- MC.E6
def entry196 : Incident := ⟨"MC.E7", "93fa6a2b4addbba2", .«恐怖袭击»⟩ -- MC.E7
def entry197 : Incident := ⟨"MC.E8", "b131d70dc5ced968", .«猎奇杀人»⟩ -- MC.E8
def entry198 : Incident := ⟨"MC.E9", "449994c5aea4a055", .«自杀»⟩ -- MC.E9
def entry199 : Incident := ⟨"MC.E10", "e052e00ebd4de687", .«连续杀人»⟩ -- MC.E10
def entry200 : Incident := ⟨"MC.E11", "aad4c3acbd89dc8d", .«银色子弹»⟩ -- MC.E11
def entry201 : Rule := ⟨"HSA.R1", "3c9c6487b3400eca", true, "古墓活尸", []⟩ -- HSA.R1
def entry202 : Rule := ⟨"HSA.R2", "2747b8874d11f53e", true, "月夜凶兽", [(⟨"狼人", none⟩, 1)]⟩ -- HSA.R2
def entry203 : Rule := ⟨"HSA.R3", "abcb39b33989d430", true, "被诅咒的土地", [(⟨"鬼魂", none⟩, 1), (⟨"纸老虎", none⟩, 1)]⟩ -- HSA.R3
def entry204 : Rule := ⟨"HSA.R4", "bb09380573cf9f20", true, "雾中夜惊梦", [(⟨"梦魇", none⟩, 1)]⟩ -- HSA.R4
def entry205 : Rule := ⟨"HSA.R5", "051fae99eb631f36", true, "高贵的血族", [(⟨"关键人物", none⟩, 1), (⟨"吸血鬼", none⟩, 1)]⟩ -- HSA.R5
def entry206 : Rule := ⟨"HSA.R6", "be0e4a29dde10659", false, "不听劝的人", [(⟨"纸老虎", none⟩, 1), (⟨"传谣人", none⟩, 1), (⟨"胆小鬼", none⟩, 1)]⟩ -- HSA.R6
def entry207 : Rule := ⟨"HSA.R7", "1c5b907b67675a2b", false, "少女大危机", [(⟨"关键人物", none⟩, 1)]⟩ -- HSA.R7
def entry208 : Rule := ⟨"HSA.R8", "e4ddf95a3f9c20a0", false, "心慌派对", [(⟨"鬼魂", none⟩, 1), (⟨"杀人狂", none⟩, 1), (⟨"求爱者", none⟩, 1)]⟩ -- HSA.R8
def entry209 : Rule := ⟨"HSA.R9", "c54e42173d3b25d1", false, "怪物们的阴谋", [(⟨"传谣人", none⟩, 1)]⟩ -- HSA.R9
def entry210 : Rule := ⟨"HSA.R10", "45321bcc4f69180f", false, "恋爱风景线", [(⟨"求爱者", none⟩, 1), (⟨"心上人", none⟩, 1)]⟩ -- HSA.R10
def entry211 : Rule := ⟨"HSA.R11", "5f97a666e019e613", false, "恐慌与妄想", [(⟨"杀人狂", none⟩, 1), (⟨"胆小鬼", none⟩, 1), (⟨"魔女", none⟩, 1)]⟩ -- HSA.R11
def entry212 : Rule := ⟨"HSA.R12", "bff7b9c362398fb9", false, "魔女遗咒", [(⟨"传谣人", none⟩, 1), (⟨"魔女", none⟩, 1)]⟩ -- HSA.R12
def entry213 : Identity := ⟨"HSA.I1", "8178e701be778aba", "丧尸", none, []⟩ -- HSA.I1
def entry214 : Identity := ⟨"HSA.I2", "120bfedd8751fe87", "传谣人", some 1, []⟩ -- HSA.I2
def entry215 : Identity := ⟨"HSA.I3", "ccf044bc55274c1b", "关键人物", none, []⟩ -- HSA.I3
def entry216 : Identity := ⟨"HSA.I4", "995352e45ad86fd5", "吸血鬼", none, ["无视友好", "不死"]⟩ -- HSA.I4
def entry217 : Identity := ⟨"HSA.I5", "11fe8ae6866fc77e", "心上人", none, []⟩ -- HSA.I5
def entry218 : Identity := ⟨"HSA.I6", "19f7c8c961d88672", "杀人狂", none, []⟩ -- HSA.I6
def entry219 : Identity := ⟨"HSA.I7", "9156abc37041e638", "梦魇", none, ["无视友好", "不死"]⟩ -- HSA.I7
def entry220 : Identity := ⟨"HSA.I8", "f9298ae5b7b7a0bb", "求爱者", none, []⟩ -- HSA.I8
def entry221 : Identity := ⟨"HSA.I9", "dc51de509aec2603", "狼人", none, ["无视友好"]⟩ -- HSA.I9
def entry222 : Identity := ⟨"HSA.I10", "717c05dfb419f3c2", "纸老虎", none, ["不死"]⟩ -- HSA.I10
def entry223 : Identity := ⟨"HSA.I11", "ee34aaaaeaf2dfd7", "胆小鬼", none, []⟩ -- HSA.I11
def entry224 : Identity := ⟨"HSA.I12", "42b203e3dcdebbaa", "鬼魂", some 1, []⟩ -- HSA.I12
def entry225 : Identity := ⟨"HSA.I13", "5394a332fa2a9911", "魔女", none, ["必定无视友好"]⟩ -- HSA.I13
def entry226 : Incident := ⟨"HSA.E1", "a34d1082256d96ac", .«不安扩散»⟩ -- HSA.E1
def entry227 : Incident := ⟨"HSA.E2", "4ad09fcaf450629b", .«亵渎杀人»⟩ -- HSA.E2
def entry228 : Incident := ⟨"HSA.E3", "9349b96b18beff2b", .«失踪»⟩ -- HSA.E3
def entry229 : Incident := ⟨"HSA.E4", "89c442d63a7fd821", .«孤守»⟩ -- HSA.E4
def entry230 : Incident := ⟨"HSA.E5", "f951bcfe712e6c71", .«死者默示录»⟩ -- HSA.E5
def entry231 : Incident := ⟨"HSA.E6", "b9a0ea7913498549", .«污秽溢出»⟩ -- HSA.E6
def entry232 : Incident := ⟨"HSA.E7", "0fda148ecc724379", .«疯狂之夜»⟩ -- HSA.E7
def entry233 : Incident := ⟨"HSA.E8", "5e9461d7ed91a550", .«言灵诅咒»⟩ -- HSA.E8
def entry234 : Incident := ⟨"HSA.E9", "cb784c537b628fd7", .«诅咒活化»⟩ -- HSA.E9
def entry235 : Incident := ⟨"HSA.E10", "e67f4b5c421dc040", .«送葬»⟩ -- HSA.E10
def entry236 : Incident := ⟨"HSA.E11", "ec0c9ce4aba8a133", .«邪气污染»⟩ -- HSA.E11
def entry237 : Rule := ⟨"WM.R1", "825f19cc6864b5ce", true, "外神合唱曲", [(⟨"关键人物", none⟩, 1), (⟨"祭品", none⟩, 1), (⟨"永生者", none⟩, 1)]⟩ -- WM.R1
def entry238 : Rule := ⟨"WM.R2", "5037d68864bcaee3", true, "巨大定时炸弹Y", [(⟨"魔女", none⟩, 1), (⟨"深潜者", none⟩, 1)]⟩ -- WM.R2
def entry239 : Rule := ⟨"WM.R3", "855013a62c19069c", true, "染血的仪式", [(⟨"魔女", none⟩, 1), (⟨"永生者", none⟩, 1)]⟩ -- WM.R3
def entry240 : Rule := ⟨"WM.R4", "81a6fafff333cd2a", true, "达贡的福音书", [(⟨"关键人物", none⟩, 1), (⟨"邪教徒", none⟩, 1), (⟨"深潜者", none⟩, 1)]⟩ -- WM.R4
def entry241 : Rule := ⟨"WM.R5", "1dd60cb9e3c7cbf7", true, "黄衣之王", [(⟨"祭品", none⟩, 1), (⟨"邪教徒", none⟩, 1)]⟩ -- WM.R5
def entry242 : Rule := ⟨"WM.R6", "d1548125354c6074", false, "伊斯之伟大种族", [(⟨"杀人狂", none⟩, 1), (⟨"时间旅者", none⟩, 1)]⟩ -- WM.R6
def entry243 : Rule := ⟨"WM.R7", "3d3febd49294f432", false, "抗争者", [(⟨"传谣人", none⟩, 1), (⟨"巫师", none⟩, 1), (⟨"杀人狂", none⟩, 1)]⟩ -- WM.R7
def entry244 : Rule := ⟨"WM.R8", "489d65c951a22237", false, "无貌之神", [(⟨"巫师", none⟩, 1), (⟨"无面者", none⟩, 1)]⟩ -- WM.R8
def entry245 : Rule := ⟨"WM.R9", "9089efdca22fc819", false, "流言四起", [(⟨"传谣人", none⟩, 1)]⟩ -- WM.R9
def entry246 : Rule := ⟨"WM.R10", "e6050d8d62682379", false, "深渊之都的私语", [(⟨"深潜者", none⟩, 1), (⟨"偏执狂", none⟩, 1)]⟩ -- WM.R10
def entry247 : Rule := ⟨"WM.R11", "82a2aaf3c6d55784", false, "疯狂的真相", [(⟨"偏执狂", none⟩, 1)]⟩ -- WM.R11
def entry248 : Rule := ⟨"WM.R12", "e72e87614b0af55a", false, "见证恐惧", [(⟨"传谣人", none⟩, 1), (⟨"目击者", none⟩, 1)]⟩ -- WM.R12
def entry249 : Identity := ⟨"WM.I1", "87ddbe3d1a86cb5c", "传谣人", some 1, []⟩ -- WM.I1
def entry250 : Identity := ⟨"WM.I2", "7e7d3d495f6a9e39", "偏执狂", none, ["必定无视友好"]⟩ -- WM.I2
def entry251 : Identity := ⟨"WM.I3", "598b034586fe404d", "关键人物", none, []⟩ -- WM.I3
def entry252 : Identity := ⟨"WM.I4", "d076d32c50552474", "巫师", some 1, []⟩ -- WM.I4
def entry253 : Identity := ⟨"WM.I5", "712479caa1fe8f93", "无面者", none, ["不死", "无视友好"]⟩ -- WM.I5
def entry254 : Identity := ⟨"WM.I6", "0fdf37f6d533f768", "时间旅者", none, ["不死"]⟩ -- WM.I6
def entry255 : Identity := ⟨"WM.I7", "9124f417c3ea7fed", "杀人狂", none, []⟩ -- WM.I7
def entry256 : Identity := ⟨"WM.I8", "a88159f182a6befc", "永生者", none, ["不死"]⟩ -- WM.I8
def entry257 : Identity := ⟨"WM.I9", "bafb13e517e76c77", "深潜者", some 1, ["无视友好"]⟩ -- WM.I9
def entry258 : Identity := ⟨"WM.I10", "b1f8d99a9e64bd59", "目击者", none, []⟩ -- WM.I10
def entry259 : Identity := ⟨"WM.I11", "a757930d06d97350", "祭品", none, ["不死"]⟩ -- WM.I11
def entry260 : Identity := ⟨"WM.I12", "1c923de7300e8655", "邪教徒", none, ["必定无视友好"]⟩ -- WM.I12
def entry261 : Identity := ⟨"WM.I13", "5f47026667c7a802", "魔女", none, ["必定无视友好"]⟩ -- WM.I13
def entry262 : Incident := ⟨"WM.E1", "6e0f6f239a2c2f3c", .«不安扩散»⟩ -- WM.E1
def entry263 : Incident := ⟨"WM.E2", "f2cad97689a31015", .«医院事故»⟩ -- WM.E2
def entry264 : Incident := ⟨"WM.E3", "55291c34be17e47a", .«发现»⟩ -- WM.E3
def entry265 : Incident := ⟨"WM.E4", "3190cef688901264", .«失踪»⟩ -- WM.E4
def entry266 : Incident := ⟨"WM.E5", "a53a44f99a6e5e82", .«廷达罗斯之嗅»⟩ -- WM.E5
def entry267 : Incident := ⟨"WM.E6", "38189941423ae337", .«暴乱»⟩ -- WM.E6
def entry268 : Incident := ⟨"WM.E7", "2f52abbc953fd963", .«灭绝之火»⟩ -- WM.E7
def entry269 : Incident := ⟨"WM.E8", "b3f917e458adf5c1", .«疯狂杀人»⟩ -- WM.E8
def entry270 : Incident := ⟨"WM.E9", "b3e0d8a13767573f", .«送葬»⟩ -- WM.E9
def entry271 : Incident := ⟨"WM.E10", "86b44b4131f32f5a", .«邪气污染»⟩ -- WM.E10
def entry272 : Incident := ⟨"WM.E11", "ac9a42d05391d1f6", .«集体自杀»⟩ -- WM.E11
def entry273 : Rule := ⟨"AHR.R1", "78449d7217e9ec90", true, "次元融合计划", [(⟨"叙述者", none⟩, 1), (⟨"次元旅者", none⟩, 1), (⟨"因果残片", none⟩, 1)]⟩ -- AHR.R1
def entry274 : Rule := ⟨"AHR.R2", "3bdf5ff75d68adde", true, "童话里的杀人鬼", [(⟨"关键人物", none⟩, 1), (⟨"童谣", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- AHR.R2
def entry275 : Rule := ⟨"AHR.R3", "f4737937e92bc993", true, "虚幻世界", [(⟨"强迫症", none⟩, 1), (⟨"提线木偶", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- AHR.R3
def entry276 : Rule := ⟨"AHR.R4", "764b0651c9eaeda9", true, "闭锁的未来", [(⟨"提线木偶", none⟩, 1), (⟨"叙述者", none⟩, 1), (⟨"强迫症", some "关键人物"⟩, 1)]⟩ -- AHR.R4
def entry277 : Rule := ⟨"AHR.R5", "c7ab9c76937efffa", true, "鹅妈妈神秘故事", [(⟨"提线木偶", none⟩, 1), (⟨"叙述者", none⟩, 1)]⟩ -- AHR.R5
def entry278 : Rule := ⟨"AHR.R6", "f5875ee60194c009", false, "傀儡之线", [(⟨"因果残片", none⟩, 1), (⟨"布道者", none⟩, 1), (⟨"平民", some "杀人狂"⟩, 1)]⟩ -- AHR.R6
def entry279 : Rule := ⟨"AHR.R7", "91680c1cf0f5c52e", false, "化身博士", [(⟨"提线木偶", none⟩, 1), (⟨"关键人物", some "主谋"⟩, 1)]⟩ -- AHR.R7
def entry280 : Rule := ⟨"AHR.R8", "6bd74f2965eb790b", false, "恶魔吹着笛子来", [(⟨"魔笛手", some "布道者"⟩, 1)]⟩ -- AHR.R8
def entry281 : Rule := ⟨"AHR.R9", "02b7be6d3d1584ba", false, "爱丽丝梦游仙境", [(⟨"爱丽丝", none⟩, 1), (⟨"传谣人", some "杀人狂"⟩, 1)]⟩ -- AHR.R9
def entry282 : Rule := ⟨"AHR.R10", "a7a39340423bba4d", false, "空想扩大病毒", [(⟨"因果残片", none⟩, 1), (⟨"传谣人", none⟩, 1), (⟨"布道者", none⟩, 1)]⟩ -- AHR.R10
def entry283 : Rule := ⟨"AHR.R11", "e3142a41fc69414c", false, "超越世界线", [(⟨"传谣人", none⟩, 1)]⟩ -- AHR.R11
def entry284 : Rule := ⟨"AHR.R12", "005bc9ff95862402", false, "难以言喻的怪物", [(⟨"布道者", none⟩, 1), (⟨"传谣人", some "强迫症"⟩, 1)]⟩ -- AHR.R12
def entry285 : Identity := ⟨"AHR.I1", "686b776e75b2919a", "主谋", none, ["无视友好"]⟩ -- AHR.I1
def entry286 : Identity := ⟨"AHR.I2", "336c9402b6a887b1", "传谣人", some 1, []⟩ -- AHR.I2
def entry287 : Identity := ⟨"AHR.I3", "1c7e6d8d7dcc642d", "关键人物", none, []⟩ -- AHR.I3
def entry288 : Identity := ⟨"AHR.I4", "bd11f022af1d7ac7", "叙述者", none, ["不死"]⟩ -- AHR.I4
def entry289 : Identity := ⟨"AHR.I5", "849f2ee0fb16a45d", "因果残片", none, []⟩ -- AHR.I5
def entry290 : Identity := ⟨"AHR.I6", "88d16a6c705994a3", "布道者", some 1, []⟩ -- AHR.I6
def entry291 : Identity := ⟨"AHR.I7", "3c80be81f17d7daf", "强迫症", none, ["必定无视友好"]⟩ -- AHR.I7
def entry292 : Identity := ⟨"AHR.I8", "cf7981e4727d9660", "提线木偶", none, ["傀儡无视友好"]⟩ -- AHR.I8
def entry293 : Identity := ⟨"AHR.I9", "2017e17baca3519c", "杀人狂", none, []⟩ -- AHR.I9
def entry294 : Identity := ⟨"AHR.I10", "e5d3dcfefe70f5ac", "次元旅者", none, ["不死"]⟩ -- AHR.I10
def entry295 : Identity := ⟨"AHR.I11", "c543bf71c343528d", "爱丽丝", none, []⟩ -- AHR.I11
def entry296 : Identity := ⟨"AHR.I12", "1e1ed1a606914cc0", "童谣", none, ["傀儡无视友好"]⟩ -- AHR.I12
def entry297 : Identity := ⟨"AHR.I13", "9b0007c5b2f0f01d", "魔笛手", none, ["无视友好"]⟩ -- AHR.I13
def entry298 : Incident := ⟨"AHR.E1", "968001edee2005de", .«冲动杀人»⟩ -- AHR.E1
def entry299 : Incident := ⟨"AHR.E2", "3b0ea24b3b278e58", .«医院事故»⟩ -- AHR.E2
def entry300 : Incident := ⟨"AHR.E3", "252c5b08a83132d0", .«奇点»⟩ -- AHR.E3
def entry301 : Incident := ⟨"AHR.E4", "641152a34f97e014", .«次元断层»⟩ -- AHR.E4
def entry302 : Incident := ⟨"AHR.E5", "90032f434a8a48a1", .«次元歪曲»⟩ -- AHR.E5
def entry303 : Incident := ⟨"AHR.E6", "54dc3a7b79390c8f", .«次元转换»⟩ -- AHR.E6
def entry304 : Incident := ⟨"AHR.E7", "3bcbc2828aa94719", .«空想事件»⟩ -- AHR.E7
def entry305 : Incident := ⟨"AHR.E8", "dfa3cb175546fa64", .«绝望之暗»⟩ -- AHR.E8
def entry306 : Incident := ⟨"AHR.E9", "e039b22845e91187", .«遗失物»⟩ -- AHR.E9
def entry307 : Incident := ⟨"AHR.E10", "261b1bc2ac9f275a", .«遗言»⟩ -- AHR.E10
def entry308 : Incident := ⟨"AHR.E11", "12475e9d03341f4f", .«隙间的阳光»⟩ -- AHR.E11
def entry309 : Rule := ⟨"LL.R1", "3688324f10c26273", true, "叛逆的世界", [(⟨"关键人物", none⟩, 1), (⟨"因果残片", none⟩, 1)]⟩ -- LL.R1
def entry310 : Rule := ⟨"LL.R2", "22eecacc8074c2fe", true, "封印的终末", [(⟨"因果残片", none⟩, 1), (⟨"不安定因子", none⟩, 1)]⟩ -- LL.R2
def entry311 : Rule := ⟨"LL.R3", "71774563dbc655cd", true, "巨大定时炸弹Z", [(⟨"主谋", none⟩, 1), (⟨"魔女", none⟩, 1)]⟩ -- LL.R3
def entry312 : Rule := ⟨"LL.R4", "49231f667bc39e0b", true, "恶魔的剧本", [(⟨"杀人狂", none⟩, 1), (⟨"监视者", none⟩, 1)]⟩ -- LL.R4
def entry313 : Rule := ⟨"LL.R5", "303729c5923728b8", true, "最终计划", [(⟨"关键人物", none⟩, 1), (⟨"杀手", none⟩, 1), (⟨"主谋", none⟩, 1)]⟩ -- LL.R5
def entry314 : Rule := ⟨"LL.R6", "fbd89382bc92fad4", false, "SNS恐慌", [(⟨"杀人狂", none⟩, 1), (⟨"网络名流", none⟩, 1), (⟨"传谣人", none⟩, 1)]⟩ -- LL.R6
def entry315 : Rule := ⟨"LL.R7", "1b09bb639e9c8994", false, "X异因子", [(⟨"不安定因子", none⟩, 1)]⟩ -- LL.R7
def entry316 : Rule := ⟨"LL.R8", "a01eec4af41e8652", false, "我才是名侦探", [(⟨"监视者", none⟩, 1), (⟨"密钥", none⟩, 1), (⟨"怪杰", none⟩, 1)]⟩ -- LL.R8
def entry317 : Rule := ⟨"LL.R9", "d1135a0bcf0976ca", false, "捏造的秘密", [(⟨"传谣人", none⟩, 1)]⟩ -- LL.R9
def entry318 : Rule := ⟨"LL.R10", "2b642eddb68b91ce", false, "真正的怪物", [(⟨"杀人狂", none⟩, 1), (⟨"密钥", none⟩, 1), (⟨"怪杰", none⟩, 1)]⟩ -- LL.R10
def entry319 : Rule := ⟨"LL.R11", "557be7ad31dea2bb", false, "神话收集者", [(⟨"网络名流", none⟩, 1), (⟨"密钥", none⟩, 1), (⟨"怪杰", none⟩, 1)]⟩ -- LL.R11
def entry320 : Rule := ⟨"LL.R12", "fec5f0235307fb56", false, "超越世界线", [(⟨"传谣人", none⟩, 1)]⟩ -- LL.R12
def entry321 : Identity := ⟨"LL.I1", "42c8a4c346633100", "不安定因子", none, ["无视友好"]⟩ -- LL.I1
def entry322 : Identity := ⟨"LL.I2", "a3bd0de93cbd862f", "主谋", none, ["无视友好"]⟩ -- LL.I2
def entry323 : Identity := ⟨"LL.I3", "3cb5a5b765c1c04e", "传谣人", some 1, []⟩ -- LL.I3
def entry324 : Identity := ⟨"LL.I4", "793f5d6a1095422f", "关键人物", none, []⟩ -- LL.I4
def entry325 : Identity := ⟨"LL.I5", "0686b8b237d57b47", "因果残片", none, []⟩ -- LL.I5
def entry326 : Identity := ⟨"LL.I6", "54b474de212701a2", "密钥", none, []⟩ -- LL.I6
def entry327 : Identity := ⟨"LL.I7", "be338391056d1c33", "怪杰", some 1, ["必定无视友好", "不死"]⟩ -- LL.I7
def entry328 : Identity := ⟨"LL.I8", "1d805adf8da6701d", "杀人狂", some 1, []⟩ -- LL.I8
def entry329 : Identity := ⟨"LL.I9", "1d8571973f95a43f", "杀手", none, ["无视友好"]⟩ -- LL.I9
def entry330 : Identity := ⟨"LL.I10", "62fe348441f11142", "监视者", some 1, ["不死"]⟩ -- LL.I10
def entry331 : Identity := ⟨"LL.I11", "d191f3ed7fd74790", "网络名流", none, []⟩ -- LL.I11
def entry332 : Identity := ⟨"LL.I12", "d5d201a2ef5ed4bd", "魔女", none, ["必定无视友好"]⟩ -- LL.I12
def entry333 : Incident := ⟨"LL.E1", "066d291502fe0a89", .«不安扩散»⟩ -- LL.E1
def entry334 : Incident := ⟨"LL.E2", "82705addb1961cda", .«代行者»⟩ -- LL.E2
def entry335 : Incident := ⟨"LL.E3", "2eeebf69a95fdf59", .«医院事故»⟩ -- LL.E3
def entry336 : Incident := ⟨"LL.E4", "ebfce947ae8ea94b", .«失踪»⟩ -- LL.E4
def entry337 : Incident := ⟨"LL.E5", "36a3098eea9bb903", .«希望之光»⟩ -- LL.E5
def entry338 : Incident := ⟨"LL.E6", "9982335bf5a21113", .«散播»⟩ -- LL.E6
def entry339 : Incident := ⟨"LL.E7", "155fe04a43af8288", .«绝望之暗»⟩ -- LL.E7
def entry340 : Incident := ⟨"LL.E8", "acadf1a7e80f6b0e", .«自白»⟩ -- LL.E8
def entry341 : Incident := ⟨"LL.E9", "52df9adba39bdfad", .«谋杀»⟩ -- LL.E9
def entry342 : Incident := ⟨"LL.E10", "947e43d0580442a4", .«遗言»⟩ -- LL.E10
def entry343 : Incident := ⟨"LL.E11", "6ecf7f38c0991c79", .«骤变»⟩ -- LL.E11
def entry344 : Action := ⟨"J.斜向移动", "159bf545c013e192", 1, true, "基础"⟩ -- J.斜向移动
def entry345 : Action := ⟨"H.不安+1", "42fdbbd3727f6eaa", 1, false, "基础"⟩ -- H.不安+1
def entry346 : Action := ⟨"H.竖向移动", "4d7db6dbc7679280", 1, false, "基础"⟩ -- H.竖向移动
def entry347 : Action := ⟨"J.竖向移动", "50fc46d4ef48c161", 1, false, "基础"⟩ -- J.竖向移动
def entry348 : Action := ⟨"H.希望+1", "5c27c5af6d52ad28", 1, false, "授予"⟩ -- H.希望+1
def entry349 : Action := ⟨"J.不安+1", "5e36027de089ce84", 2, false, "基础"⟩ -- J.不安+1
def entry350 : Action := ⟨"J.禁止友好", "6066530471fc0f7e", 1, false, "基础"⟩ -- J.禁止友好
def entry351 : Action := ⟨"H.禁止密谋", "674ce67f96a9310b", 1, false, "基础"⟩ -- H.禁止密谋
def entry352 : Action := ⟨"J.友好+1", "7d911c7c1703cc48", 1, false, "AHR"⟩ -- J.友好+1
def entry353 : Action := ⟨"J.不安-1", "88eb035768198f20", 1, false, "基础"⟩ -- J.不安-1
def entry354 : Action := ⟨"J.密谋+1", "9133f3e90e9165d1", 1, false, "基础"⟩ -- J.密谋+1
def entry355 : Action := ⟨"J.密谋+2", "9166a9829c179665", 1, true, "基础"⟩ -- J.密谋+2
def entry356 : Action := ⟨"H.友好+1", "9632363b7e980589", 1, false, "基础"⟩ -- H.友好+1
def entry357 : Action := ⟨"H.禁止移动", "9f1c884acd608765", 1, true, "基础"⟩ -- H.禁止移动
def entry358 : Action := ⟨"H.友好+2", "9fd7dba087c05115", 1, true, "基础"⟩ -- H.友好+2
def entry359 : Action := ⟨"J.绝望+1", "ae549cabeba59eef", 1, true, "授予"⟩ -- J.绝望+1
def entry360 : Action := ⟨"H.不安+2", "b96d49d6fad7793a", 1, true, "AHR"⟩ -- H.不安+2
def entry361 : Action := ⟨"J.横向移动", "c696d80b63988b64", 1, false, "基础"⟩ -- J.横向移动
def entry362 : Action := ⟨"J.禁止不安", "d04d807ece713731", 1, false, "基础"⟩ -- J.禁止不安
def entry363 : Action := ⟨"H.横向移动", "db155fa654346cee", 1, false, "基础"⟩ -- H.横向移动
def entry364 : Action := ⟨"H.不安-1", "ff109cfbc9d72b9d", 1, true, "基础"⟩ -- H.不安-1

def characters : List Character := [
  entry1, entry2, entry3, entry4, entry5, entry6, entry7, entry8,
  entry9, entry10, entry11, entry12, entry13, entry14, entry15, entry16,
  entry17, entry18, entry19, entry20, entry21, entry22, entry23, entry24,
  entry25, entry26, entry27, entry28, entry29, entry30, entry31, entry32,
  entry33, entry34, entry35, entry36, entry37]

def rules : List Rule := [
  entry38, entry39, entry40, entry41, entry42, entry43, entry59, entry60,
  entry61, entry62, entry63, entry64, entry65, entry66, entry67, entry68,
  entry69, entry70, entry92, entry93, entry94, entry95, entry96, entry97,
  entry98, entry99, entry100, entry101, entry102, entry103, entry104, entry129,
  entry130, entry131, entry132, entry133, entry134, entry135, entry136, entry137,
  entry138, entry139, entry140, entry165, entry166, entry167, entry168, entry169,
  entry170, entry171, entry172, entry173, entry174, entry175, entry176, entry201,
  entry202, entry203, entry204, entry205, entry206, entry207, entry208, entry209,
  entry210, entry211, entry212, entry237, entry238, entry239, entry240, entry241,
  entry242, entry243, entry244, entry245, entry246, entry247, entry248, entry273,
  entry274, entry275, entry276, entry277, entry278, entry279, entry280, entry281,
  entry282, entry283, entry284, entry309, entry310, entry311, entry312, entry313,
  entry314, entry315, entry316, entry317, entry318, entry319, entry320]

def identities : List Identity := [
  entry44, entry45, entry46, entry47, entry48, entry49, entry50, entry51,
  entry71, entry72, entry73, entry74, entry75, entry76, entry77, entry78,
  entry79, entry80, entry81, entry82, entry105, entry106, entry107, entry108,
  entry109, entry110, entry111, entry112, entry113, entry114, entry115, entry116,
  entry117, entry141, entry142, entry143, entry144, entry145, entry146, entry147,
  entry148, entry149, entry150, entry151, entry152, entry153, entry177, entry178,
  entry179, entry180, entry181, entry182, entry183, entry184, entry185, entry186,
  entry187, entry188, entry189, entry213, entry214, entry215, entry216, entry217,
  entry218, entry219, entry220, entry221, entry222, entry223, entry224, entry225,
  entry249, entry250, entry251, entry252, entry253, entry254, entry255, entry256,
  entry257, entry258, entry259, entry260, entry261, entry285, entry286, entry287,
  entry288, entry289, entry290, entry291, entry292, entry293, entry294, entry295,
  entry296, entry297, entry321, entry322, entry323, entry324, entry325, entry326,
  entry327, entry328, entry329, entry330, entry331, entry332]

def incidents : List Incident := [
  entry52, entry53, entry54, entry55, entry56, entry57, entry58, entry83,
  entry84, entry85, entry86, entry87, entry88, entry89, entry90, entry91,
  entry118, entry119, entry120, entry121, entry122, entry123, entry124, entry125,
  entry126, entry127, entry128, entry154, entry155, entry156, entry157, entry158,
  entry159, entry160, entry161, entry162, entry163, entry164, entry190, entry191,
  entry192, entry193, entry194, entry195, entry196, entry197, entry198, entry199,
  entry200, entry226, entry227, entry228, entry229, entry230, entry231, entry232,
  entry233, entry234, entry235, entry236, entry262, entry263, entry264, entry265,
  entry266, entry267, entry268, entry269, entry270, entry271, entry272, entry298,
  entry299, entry300, entry301, entry302, entry303, entry304, entry305, entry306,
  entry307, entry308, entry333, entry334, entry335, entry336, entry337, entry338,
  entry339, entry340, entry341, entry342, entry343]

def actions : List Action := [
  entry344, entry345, entry346, entry347, entry348, entry349, entry350, entry351,
  entry352, entry353, entry354, entry355, entry356, entry357, entry358, entry359,
  entry360, entry361, entry362, entry363, entry364]

end Forward.Tables
