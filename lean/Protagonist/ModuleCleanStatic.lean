import Protagonist.ModuleCleanEval

/-! F4 实际公开格可能读取的八类键。其余文本由字段类型隔离，
    只有 phase 使用专门的可达终局或在局阶段证明。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000

def publishedSort (s : String) := ["卡","区域","牌","牌区","位置","种类","席","模组"].contains s
def checkedExpr := scan publishedSort (fun _ _ => true) (fun _ => true)

def checkedOffer : Offer → Bool
  | .auto => true
  | .draw xs | .select _ xs | .words _ _ xs => checkedExpr xs
  | .matchRows _ _ xs ys => checkedExpr xs && checkedExpr ys

def checkedNode (n : Node) :=
  checkedOffer n.offer && n.effect.pre.all (fun w => checkedExpr w.2) &&
    n.effect.patch.all (fun w => checkedExpr w.2)

theorem nodes_checked : Round.program.nodes.all checkedNode = true := by decide +kernel

theorem constants_checked :
    (Flow.seed ++ Round.extra).all (fun w => checks publishedSort w.2) = true := by decide +kernel

theorem library_checked : Round.program.library.all (fun d => checkedExpr d.body) = true := by
  decide +kernel

end Joint.ModuleSupport.Delta
