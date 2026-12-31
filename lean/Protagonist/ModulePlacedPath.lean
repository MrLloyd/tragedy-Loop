import Protagonist.ModulePlacedPrefix
import Protagonist.ModuleRoundSeats

/-! 密钥日的生效窗口。下一轮从分流开始，复原清表。轮末本身的揭示不能沿同轮
    返回后手放置。友好提交和后段是不可分割的限牌因果对，分别保留原节点与输出。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

def startKeys := ["首队长","轮前","手下初区","字母","商议","复原"]
def offKeys := beforeReset ++ ["整组推理"] ++ endingKeys
def resetKeys (n : Node) :=
  n.key == "复原" && Agree.containsWrite n.effect.pre "keyDays" (Casting.expr "G5.清密钥") &&
  !(n.effect.patch.map Prod.fst).contains "keyDays"
def sourcesKey : List Nat := [109,503,510,312,207,216,218,222,311]

def nearKeys (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k =>
    (!startKeys.contains k || (!Tagged.allowed n.point "揭示" &&
      (startKeys.contains n.key || (n.key == "分流" && ["商议","手下初区"].contains k)))) &&
    (offKeys.contains k || (stableField n "loop" &&
      ((resetKeys n && !Tagged.allowed n.point "揭示") ||
      (!offKeys.contains n.key &&
       ((k == "友好后段" && n.key != "友好后段" && [203,212,215,216,217].contains n.point) ||
       (n.key == "友好后段" && k != "友好后段" && n.point == 204) ||
       (k != "友好后段" && n.key != "友好后段" &&
         (sourcesKey.contains n.point || (stableField n "keyDays" && !Tagged.allowed n.point "揭示"))))))))
  | _ => true

theorem key_routes : program.nodes.all fun n => n.effect.exits.all fun x =>
    nearKeys n (target x.2) := by decide +kernel

end Joint.ModuleSupport.Delta
