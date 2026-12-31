import Protagonist.ModuleOriginsCheck

/-! 同一列中的轮初实物、附区与 LL 资格。强制盘只在出口出现后读取。
    G6 两种授牌按各自条件反查，LL 三种终局按已授权的同一组排列核对。 -/
namespace Joint.ModuleSupport.Origins

def GrantOK (c : Context) (p : Scope) (s : Section) : Prop :=
  let b := s.start.post
  let extra := p.plan.x.any (["BTX+.R13","AHR.R11","LL.R12"].contains ·)
  let last := b.cycle == c.header.loops
  let granted := fun card => s.body.any fun r => r.kind == "授予" && r.msg.2[1]? == some card
  let full := s.exit.isSome || s.body.any (·.kind == "盘面")
  let due := (p.m == "AHR" || p.m == "LL") && c.happened (b.cycle-1) ["遗言"]
  let called := c.notifications.any fun r =>
    r.prior.cycle + 1 == b.cycle && r.kind == "友好声明" && r.msg.2.head? == some "AI"
  let positive := granted "希望+1"
  let negative := granted "绝望+1"
  let story := c.events.any fun e => e.start.prior.cycle + 1 == b.cycle && e.code == "遗言" &&
    e.announced && !p.names.contains "黑猫"
  (if positive && due then True else
   if !full && !positive || (positive && called) then True else
     positive = true ↔ ((last && extra) || (due && story)) = true ∨ Selected (hope p s)) ∧
  (if !full && !negative then True else
     negative = true ↔ ((p.m == "AHR" && b.cycle == 1) || (extra && b.cycle % 2 == 0)) = true ∨
       Selected (despair p s))

def InitialOK (p : Scope) (s : Section) : Bool :=
  let b := s.start.post
  let before := s.start.prior
  let after := (s.body.getLast?.map (·.post)).getD b
  let prior := b.cycle > 1
  let bound := p.plan.x.contains "BTX.R6" || p.plan.x.contains "BTX+.R6"
  let inc := prior && p.plan.x.contains "MC.R12" && before.meter ≤ 2
  let meterOK := after.meter == b.meter + (if inc then 1 else 0)
  let karmic := b.living.all fun a =>
    let wanted := if bound && prior && 0 < before.friendly a then 2 else 0
    let actual := after.count a "不安"
    actual == wanted || (a == "学者" && actual == wanted + 1)
  let mz := p.plan.y == "MZ.R1" || p.plan.x.contains "MZ.R11"
  let available := b.living.filter before.dead.contains
  let forced := if mz && prior && !available.isEmpty then 1 else 0
  let cards := after.attached.filter (fun (a,_) => !Make.boards.contains a)
  let valid := cards.length == forced && cards.all (fun (a,n) => n == 1 && available.contains a)
  meterOK && karmic && valid

def StartOK (c : Context) (p : Scope) (s : Section) : Prop :=
  let after := (s.body.getLast?.map (·.post)).getD s.start.post
  let hosts := after.attached.filter (fun (a,_) => Make.boards.contains a)
  let ghost := p.plan.y == "HSA.R3"
  let witch := p.plan.x.contains "HSA.R12"
  ((GrantOK c p s ∧ (if s.exit.isNone then True else InitialOK p s = true)) ∧
      (if hosts.isEmpty then True else decide ((hosts.map Prod.snd).sum ≤ ghost.toNat + witch.toNat) = true)) ∧
    ∀ x ∈ hosts, if x.2 == 1 then Selected (host c p s x.1 "")
      else Selected (host c p s x.1 "鬼魂") ∧ Selected (host c p s x.1 "魔女")

def LettersOK (c : Context) (p : Scope) (r : Read) : Prop :=
  if p.m != "LL" then True else
  let s := r.prior
  let excluded := fun k => p.plan.x.contains
    (if k == "A" then "LL.R10" else if k == "B" then "LL.R11" else "LL.R8")
  let orders := (Rule.Finale.orders.map Prod.snd).filter (authorized c)
  let off := Selected (letters p r)
  if s.phase == "轮末" && r.post.phase == "C推理" then
    excluded "C" = true ∧ ¬off
  else if s.phase == "轮末" && r.post.phase == "决战准备" && excluded "C" then off
  else if r.msg.1 == "终局" && s.phase == "轮末" then
    let complete := r.msg.2 == ["0","1","2"]
    let ordinary := orders.any fun order =>
      let allowed := order.zipIdx.filterMap (fun (k,i) => if excluded k then none else some (toString i))
      allowed == r.msg.2
    if complete && !ordinary then off
    else ordinary = true ∧ (if complete then True else ¬off)
  else if r.msg.1 == "终局" && (s.phase == "6" || s.phase == "9") then
    let which := if s.phase == "6" then "B" else "A"
    let marks := if which == "B" then 6 ≤ s.contacts.length else 5 ≤ s.deaths.length
    let found := orders.any fun order => order.zipIdx.any fun (k,i) =>
      k == which && r.msg.2 == [toString i]
    (excluded which && decide marks && found) = true ∧ ¬off
  else True

variable {c : Context} {p : Scope} {s : Section} {r : Read}

theorem grant (seen : Indexed c) (mem : s ∈ c.starts) (live : Present p s.start.post.living) :
    Check (source c p) (grantRows c p s) (GrantOK c p s) := by
  unfold grantRows GrantOK
  exact .append
    (.cases (fun _ => .nil) (fun _ => .cases (fun _ => .nil) (fun _ =>
      checks_settle (hope_faces live) (hope_iff seen mem live))))
    (.cases (fun _ => .nil) (fun _ =>
      checks_settle (despair_faces live) (despair_iff seen mem live)))

theorem start (seen : Indexed c) (mem : s ∈ c.starts)
    (live : Present p s.start.post.living) (names : Present p p.names) :
    Check (source c p) (startRows c p s) (StartOK c p s) := by
  unfold startRows StartOK
  refine .append (.append (.append (grant seen mem live)
    (.cases (fun _ => .nil) (fun _ => .guard)))
    (.cases (fun _ => .nil) (fun _ => .guard))) (.all ?_)
  rintro ⟨z,n⟩ atZone
  have area : z ∈ Make.boards := List.contains_iff_mem.mp (List.mem_filter.mp atZone).2
  exact .cases (fun _ => checks_some (host_faces names) (host_iff seen mem area (k := "") (by simp) names))
    (fun _ => .append
      (checks_some (host_faces names) (host_iff seen mem area (k := "鬼魂") (by simp) names))
      (checks_some (host_faces names) (host_iff seen mem area (k := "魔女") (by simp) names)))

theorem letter (seen : Indexed c) (mem : r ∈ c.notifications)
    (live : Present p (qualificationNames p.names)) :
    Check (source c p) (LLrows c p r) (LettersOK c p r) := by
  have yes := checks_some (letters_faces (r := r) live) (letters_iff seen mem live)
  have no := checks_none (key := "LL/资格/" ++ toString r.index) (ρ := source c p) (letters_faces (r := r) live)
  unfold LLrows LettersOK
  refine .cases (fun _ => .nil) (fun _ => ?_)
  refine .cases (fun _ => .guarded no) (fun _ => ?_)
  refine .cases (fun _ => yes) (fun _ => ?_)
  refine .cases (fun _ => ?_) (fun _ => .cases (fun _ => .guarded no) (fun _ => .nil))
  exact .cases (fun _ => yes) (fun _ => .guarded (.cases (fun _ => .nil) (fun _ => no)))

end Joint.ModuleSupport.Origins
