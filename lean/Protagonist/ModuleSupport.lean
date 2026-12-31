import Protagonist.ModuleIdentity

namespace Joint.ModuleSupport
open Support

def Context.factors (c : Context) (p : Scope) : List Factor :=
  p.cover ++ c.notifications.flatMap (noticeRows c p) ++ c.events.flatMap (eventRows p) ++
    c.events.flatMap (fakeRows c p) ++ c.ends.flatMap (endRows c p) ++
    c.starts.flatMap (startRows c p)

def seed (fs : List Factor) : Branch :=
  ⟨(fs.flatMap (fun f => f.axes.flatMap atoms)).eraseDups,[]⟩

def joint (fs : List Factor) : Bool :=
  (Network.support 0 (seed fs) fs []).isSome

def Context.empty (c : Context) :=
  c.events.isEmpty && c.ends.isEmpty && c.starts.isEmpty && c.notifications.isEmpty

/-- 原位上只做必要关系的共同支持检查。loaded 如提供则为 Make.loadSlots 的原结果。
    生成中依旧使用原域的顺序、商余及完整槽，支持不改变原地址。 -/
def Context.keep (c : Context) (y : String) (x names : List String) (partialRoles : Assigned)
    (days : Option Make.Calendar := none) (extras : Option Lean.Json := none)
    (loaded : Option Structure := none) : Bool :=
  if c.header.m == "FS" || c.empty then true else
  match candidatePlans c.header.m y x extras loaded with
  | none => true
  | some ps => (scopes c.header.m ps names partialRoles days extras).any fun p =>
    joint (c.factors p)

end Joint.ModuleSupport
