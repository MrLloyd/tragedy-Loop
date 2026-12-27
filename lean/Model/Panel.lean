import Model.Opening
namespace Forward

abbrev Panel := List (List String × List String)
def panel (c : Config) (p : Core) : Panel := Id.run do
  let b := p.board
  let mut xs : Panel := [(["轮"],[toString p.loop]),(["日"],[toString p.day]),(["阶段"],[p.phase])]
  if let some i := p.leader then xs := (["队长"],[toString i.val]) :: xs
  for (a,z) in b.loc do
    xs := (["角色",a],[z,if b.dead.contains a then "死" else "活"]) :: xs
  for ((a,k),n) in b.tokens do
    if n > 0 && (boards.contains a || b.position a != "候场") then xs := (["实物",a,k],[toString n]) :: xs
  if let some z := b.territory then xs := (["领地"],[z]) :: xs
  if let some n := b.meter then
    xs := (["槽"],[toString n]) :: xs
    if c.m == "AHR" then xs := (["世界"],[toString (n%2)]) :: xs
  let attachments := b.ex.map Prod.snd
  for z in attachments.eraseDups do
    if z != "库存" then xs := (["附着",z],[toString (attachments.count z)]) :: xs
  for z in p.limits.blocked.eraseDups do xs := (["封锁",z],["有效"]) :: xs
  for (a,w) in b.zones do
    match w with
    | .hidden t => xs := (["放置",a.owner.name,t],["背"]) :: xs
    | .revealed t => xs := (["放置",a.owner.name,t],[a.kind]) :: xs
    | .used | .excluded => xs := ([if w == .used then "已用" else "除外",a.owner.name,a.kind],["1"]) :: xs
    | _ => pure ()
  if c.m == "LL" then
    for k in ["死亡","沟通"] do
      let marks := (p.past k "局").flatten.eraseDups
      if !marks.isEmpty then xs := (["标志",k],marks) :: xs
  return xs

def panelDelta (old new : Panel) :=
  let keys := old.map Prod.fst ++ new.map Prod.fst
  -- 消息顺序只取决于公开键，不能泄露手牌或暗牌枚举顺序。
  (keys.mergeSort (· ≤ ·)).eraseDups.filterMap fun k =>
    if old.lookup k == new.lookup k then none else some (k ++ ["="] ++ (new.lookup k).getD ["撤下"])

def differences (c : Config) (a b : Core) : List Message :=
  let changes := panelDelta (panel c a) (panel c b)
  let hidden := c.entities.filterMap fun k =>
    if currentRole c a.board k == currentRole c b.board k then none
    else some [k,(currentRole c b.board k).getD "无"]
  (if changes.isEmpty then [] else [announce "盘面" (changes.flatMap (· ++ [";"]))]) ++
  if hidden.isEmpty then [] else [⟨["J"],"身份变化",hidden.flatten⟩]

end Forward
