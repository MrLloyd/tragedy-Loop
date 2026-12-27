import HistoryRules.Optional
import HistoryRules.Session

namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental

/-- 实际入口的唯一分派。每次会话请求独立创建读集表和子表达式缓存。 -/
def worker : Worker Memo := optionalWorker

variable {a : Audience} {ws : List String}

/-- 覆盖包括静默、自动和所有原始重复边，未以首盘构造作任何前提。 -/
theorem exact_solution (c : Cache a ws) (h key : String) :
    (∃ d, c.depth ≤ d ∧ key ∈ keys (searchAt worker c h d).hits) ↔
      Inverse.Solution a h key := search_solution worker c h key

theorem exact_future (c : Cache a ws) (h : String) {d : Nat} (le : c.depth ≤ d) :
    Exact ws d (searchAt worker c h d).cache.jobs := search_future worker c h le

theorem start_iff {h : String} {d : Nat} {z : ResultSet}
    (ok : beginAt worker a ws h d = .ok z) : z.Ok a ws h d := begin_ok ok

theorem continue_iff {s : Saved} {h : String} {d : Nat} {z : ResultSet}
    (ok : resumeAt worker s a h d = .ok z) : z.Ok a s.starts h d := resume_ok ok

/-- 验收工具在已重放的原始前缀上截取窗口。按与原增量递归相同的预算比较。 -/
theorem window_iff (h key : String) (xs : Forest a) :
    key ∈ keys (run worker h xs).hits ↔
      key ∈ keys (output h (xs.flatMap (resume h))) := by
  rw [mem_keys,mem_keys,run_reads,resume_reads]

end HistoryRules
