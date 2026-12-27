import Model.Engine
namespace Forward

/-- 每项的权覆盖它在下一个玩家输入前展开的子任务。选择点本身不消耗自动秩。 -/
def Program.weight (j : Program) (opening : Bool) : Nat :=
  match j with
  | .optional | .action .openingMenu | .incident (.area _) | .phase (.world _) | .friend .wizard
  | .friend (.next (.delegate ..)) | .friend (.next (.transfer ..)) | .action (.place _)
  | .friend (.next (.ninja _)) | .friend (.next (.publish _)) | .ending .deduction => 0
  | .phase (.death _) => 9
  | .phase .forced | .post _ => 14
  | .action .openingForced | .action .directions | .action (.increase _) | .action (.decrease _)
  | .friend (.next (.meter _)) | .friend (.next (.revive ..)) => 12
  | .phase .nextDay => 26
  | .phase .dusk => 20
  | .action .cult => 25
  | .ending .branch => 21
  | .ending .loopEnd => 24
  | .action .exitStep => if opening then 1 else 25
  | .corpse .. => 21
  | .action .collect => 40
  | .phase .rotate => 90
  | .incident .toRotation => 91
  | .incident .endEvent => 125
  | .incident (.effect plan) => 28 * (plan.rest.length+1)
  | .incident .event => 196
  | .friend (.next (.invoke _)) => 85
  | .friend (.finishUse ..) => 32
  | .friend (.use _) => 130
  | .friend (.refuse ..) => 131
  | .action .appear | .action .morning | .action .startPlay | .action .flip
  | .phase (.detach _) | .ending .reward | .ending .snapshot | .incident (.phenomenon ..) => 1

def Frozen.pending (f : Frozen) (opening : Bool) : Nat :=
  if f.remaining.isEmpty then 14 * (f.completion.filter Completion.trigger).length else (f.remaining.map (·.weight opening)).sum

def Frame.weight (opening : Bool) : Frame → Nat
  | .run j => j.weight opening
  | .submit f => f.pending opening + 3 + if f.requests.any (fun r => match r.effect with
      | .kill _ => true
      | _ => false) then 9 else if f.source == "触发" && f.writes.any (·.args[1]? == some "密钥") then 4 else 0
  | .tail f => f.pending opening + 2
  | .resumeAt f => f.pending opening + 1
  | .completed f => 14 * (f.completion.filter Completion.trigger).length + 1

def autoRank (s : State) : Nat :=
  match s.now.pc with
  | .before => 20
  | .discuss => 19
  | .reset => 18
  | .prepare | .judge .. => 1
  | .active =>
    let opening := s.now.phase == "轮初" && s.now.demands.isEmpty
    let due := s.now.phase == "9" && s.now.tasks.any (·.due == ⟨s.now.loop,s.now.day,"日末"⟩)
    let reserve := if s.now.phase == "9" && !s.now.stack.any (· == job (.phase .dusk)) then
        (if due then 4 else 0) else 0
    (s.now.stack.map (Frame.weight opening)).sum + reserve
  | _ => 0

abbrev Fault := Nat × String

def userLabels (ls : List Label) := ls.filter (· != .auto)

structure Expansion (s : State) (input : List Label) where
  state : State
  labels : List Label
  exactReplay : replay s labels = .ok state
  exactInput : userLabels labels = input

def Expansion.cons {s t : State} {l : Label} {ls : List Label}
    (h : step s l = .ok t) (r : Expansion t ls) :
    Expansion s (if l == .auto then ls else l::ls) where
  state := r.state
  labels := l::r.labels
  exactReplay := by simp [replay,h,r.exactReplay]
  exactInput := by
    have eq := r.exactInput
    unfold userLabels at *
    cases l <;> simp [eq]

def expand (s : State) (ls : List Label) : Except Fault (Expansion s ls) :=
  match instruction s with
  | .error e => .error (s.log.length,e)
  | .ok (.auto _) =>
    match h : step s .auto with
    | .error e => .error (s.log.length,e)
    | .ok t =>
      if w : autoRank t < autoRank s then
        (expand t ls).map (fun r => Expansion.cons h r)
      else .error (s.log.length,"自动秩未下降")
  | .ok _ =>
    match ls with
    | [] => .ok ⟨s,[],rfl,rfl⟩
    | l::rest =>
      match h : step s l with
      | .error e => .error (s.log.length,e)
      | .ok t =>
        if a : l == .auto then .error (s.log.length,"只接受选择或抽取") else
          (expand t rest).map (fun r => by simpa [a] using Expansion.cons h r)
termination_by (ls.length,autoRank s)
decreasing_by
  · exact Prod.Lex.right _ w
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
end Forward
