import Protagonist.Search

/-! 一个有限地址内的所有相容停点。每条路径沿同一制作、完整日志和续点取值。
命中本点和向下展开是两件独立的事。按键去重留给发布层。 -/
namespace Joint
open Rule Machine

structure Forest where
  states : List State := []
  steps : Nat := 0
  cuts : Nat := 0
  failed : Bool := false
  deriving Inhabited

namespace Forest

/-- 仅合并各条完整后缀的解。子支为空只表示此深度内没有相容停点。 -/
def join (a b : Forest) : Forest :=
  ⟨a.states ++ b.states, a.steps + b.steps, a.cuts + b.cuts, a.failed || b.failed⟩

def collect (f : Label → Forest) (xs : List Label) : Forest :=
  xs.foldr (fun l acc => (f l).join acc) {}

def follow (s : State) (n : Normal) (visit : State → Forest) (l : Label) : Forest :=
  match execute Round.program s n l with
  | .error _ => {failed := true}
  | .ok t =>
    let r := visit t
    {r with steps := r.steps + 1}

/-- 结构提示可提前检查牌与位置。全域格直接读取原始标签域。 -/
def labels (fast : Bool) (h : Target) (s : State) (n : Normal) : List Label :=
  if fast then nextRows {} h s n else n.labels

def children (fast : Bool) (h : Target) (s : State) (visit : State → Forest) : Forest :=
  match normalize Round.program s with
  | .error _ => {failed := true}
  | .ok none => {}
  | .ok (some n) => collect (follow s n visit) (labels fast h s n)

/-- 每一授权列及选择组都只能追加。首次不符即剪去其全部后继，
    相符时保留每个合法静默尾。延迟子树求值，避免在检查前展开。 -/
def inspect (h : Target) (s : State) (descend : Unit → Forest) : Forest :=
  if fits h s then
    let r := descend ()
    if exactView h s then {r with states := s :: r.states} else r
  else {cuts := 1}

end Forest

def forest (fast : Bool) (h : Target) (s : State) : Nat → Forest
  | 0 => Forest.inspect h s (fun _ => {})
  | d+1 => Forest.inspect h s (fun _ =>
      Forest.children fast h s (fun t => forest fast h t d))

end Joint
