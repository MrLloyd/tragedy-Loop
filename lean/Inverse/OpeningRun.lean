import Inverse.OpeningQuery
import Inverse.SharedChecks
import Inverse.ViewCache
import Inverse.Swap

namespace Inverse.Opening
open Lean Rule OpeningProof

/-- 两个缓存分别携带与解析及观察结果相等的证明。生命周期限本次请求。 -/
private def checks (a : Audience) (h : String) :
    SharedChecks.Checks a h Swap.Cache (ViewCache.Cache a h) :=
  ⟨Swap.parse,ViewCache.check,Swap.parse_eq,ViewCache.check_eq⟩

def shared (a : Audience) (h : String) (b : Board) (p : Page) : Hits :=
  SharedChecks.scanPage (checks a h) familyKey b.paths Swap.empty
    (ViewCache.empty a h) [] p.texts

theorem shared_eq (a : Audience) (h : String) (b : Board) (p : Page) :
    shared a h b p = direct a h b p := by
  unfold shared
  rw [SharedChecks.scanPage_eq]
  rfl

def runQuery (a : Audience) (h : String) (offset limit : Nat) (d : Option Nat) :
    Result (Page × Hits) := do
  let b ← board a h
  let p ← page b offset limit
  let hits := shared a h b p
  match d with
  | none => return (p,hits)
  | some i => return (p,hits ++ projectHits familyKey (roundHits a h i))

/-- 逐项相等，含解析/分页失败、错误、顺序、原配置和显式核验轮次。 -/
theorem runQuery_eq (a : Audience) (h : String) (offset limit : Nat) (d : Option Nat) :
    runQuery a h offset limit d = query a h offset limit d := by
  cases d <;> simp only [runQuery,query,shared_eq,direct,checked,combined,projectHits,
    List.map_append]

end Inverse.Opening
