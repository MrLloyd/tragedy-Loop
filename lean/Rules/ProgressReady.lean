import Space.SafetyDirect
import Rules.DealSafetyReach

namespace Rule.Progress
open Machine Rule.Space Rule.Space.Safety Rule.Space.Cost

/-- 固定证书只含地址。点内的表达、模式、分支和出口全部由实装程序重新核验。 -/
def directKeys := ["首队长", "手下初区", "商议", "复原", "决战准备", "判定", "轮初提交", "轮初尾", "轮初步尾", "轮初任意", "轮初附身提交", "轮初附身尾", "轮初附身完成", "登场", "日初",
 "感应提交", "感应尾", "开始放置", "翻开", "方向", "方向尾", "增加", "增加提交", "增加尾", "减少", "减少提交", "减少尾", "回收", "五尾", "六强制", "六提交", "六尾",
 "任意死时提交", "任意死时尾", "任意完成", "余段复核", "任意完成后", "尸密", "尸密提交", "尸密尾", "事件尾", "事件尾提交", "事件尾完成", "日末提交", "日末完成", "日末完成后",
 "进入交替", "交替", "换日", "九日槽", "九日槽尾", "九附身提交", "九附身死时提交", "九附身死时尾", "九附身尾", "九附身续", "九取下", "九前步尾", "九强制提交", "九强制死时提交",
 "九强制死时尾", "九强制完成", "九完成后", "轮末", "奖励", "快照", "七调用", "七死时提交", "七死时尾", "七死时/2提交", "七死时/2尾", "七死时/3提交", "七死时/3尾",
 "七死时/4提交", "七死时/4尾", "七死时/5提交", "七死时/5尾", "七死时/6提交", "七死时/6尾", "七完成后", "七愚者", "七愚者尾", "七现象", "御神木提交", "御神木尾", "友好后段",
 "转附", "学者调槽", "调槽提交", "调槽尾", "友好复活提交", "复活尾", "异界复活", "异界提交", "异界死时提交", "异界死时尾", "友好续成", "友好续提交", "友好续尾", "妹妹外层续成",
 "妹妹外层续提交", "妹妹外层续尾", "友好巫师提交", "友好触发增加", "友好触发死亡", "友好死时提交", "友好死时尾", "妹妹外层巫师提交", "妹妹外层触发增加", "妹妹外层触发死亡", "妹妹外层死时提交",
 "妹妹外层死时尾", "友好返回", "妹妹外层返回"]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem direct_ok : directKeys.all (automaticCheck Round.program) = true := by
  decide +kernel

theorem reachable_direct {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ directKeys) : Safety.Progress Round.program s :=
  checked_progress verified (Invariant.reachable_layout init reachable).1 pc
    (List.all_eq_true.mp direct_ok k keys)
end Rule.Progress
