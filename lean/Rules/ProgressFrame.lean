import Space.SafetyFrame
import Rules.Round

namespace Rule.Progress
open Casting Rule.Space.Safety

def lockKeys := ["LL.验锁","LL.当前背叛","F1.C","F1.A"]
def lockReads := ["phase","winners","沟通","letters","死亡","m","y","x","roleMap","attached",
    "meter","dead","loc","tokens","roster"]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem lock_closed : sealedReads Round.program.library lockReads lockKeys = true := by decide +kernel

theorem frame_read {s t : Snapshot} (env : Row)
    (fixed : ∀ k, k ≠ "finaleRecords" → s.now.lookup k = t.now.lookup k) :
    eval Round.program.library s env (.call "LL.验锁" (f "phase")) =
    eval Round.program.library t env (.call "LL.验锁" (f "phase")) := by
  have keep : "finaleRecords" ∉ lockReads := by decide
  exact frame_eval (fun k m => fixed k (fun e => keep (e ▸ m)))
    _ lock_closed _ _ (by decide +kernel)

end Rule.Progress
