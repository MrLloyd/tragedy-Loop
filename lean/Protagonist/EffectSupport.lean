import Protagonist.CastFilter

/-! E/T/O 的共用发布因子。只取正式 pre、冻结计算、patch 和发布式，
    不选择出口，不构造 pc、子状态或完整 Label，不请求或填入执行缓存。 -/
namespace Joint.EffectSupport
open Rule Machine

def published (s : State) (n : Normal) (values : List V) : Result (List Message) := do
  let env := (← bindValues n.binding values) ++ n.env
  let (raw,next) ← executePatch Round.program s n env
  let post := restrict Round.program.schema n.node.point next
  messages (← eval Round.program.library post [("原消息",raw)] Round.program.publish)

def receipts (h : Target) (ms : List Message) :=
  let counts := (h.map View.seat).map fun i => (project i ms).countP (fun m => m.1 == "选择")
  if counts.any (· != 0) then [counts] else []

def tests (h : Target) (s : State) (ms : List Message) :=
  let groups := groupsOf h s ++ receipts h ms
  h.zipIdx.flatMap fun (v,k) =>
    [("O/发布/" ++ v.seat,decide (visible s v.seat ++ (project v.seat ms).map canon <+: v.msgs)),
     ("O/组/" ++ v.seat,decide (groupColumn groups k <+: v.counts))]

def keep (h : Target) (s : State) (n : Normal) (vs : List V) :=
  match published s n vs with
  | .error _ => true
  | .ok ms => CastFilter.allow (tests h s ms)

theorem delta {s n l t} (e : execute Round.program s n l = .ok t) :
    ∃ ms, published s n l.values = .ok ms ∧
      ∃ r pc, t = record s l ms r pc := by
  unfold execute at e
  simp only [SlotBridge.bindOK] at e
  obtain ⟨env,a,⟨raw,u⟩,b,cs,_,⟨_,out⟩,_,pc,_,v,c,ms,d,r⟩ := e
  exact ⟨ms,by simp only [published,SlotBridge.bindOK]; exact ⟨env,a,(_,u),b,v,c,d⟩,
    _,pc,(Except.ok.inj r).symm⟩

theorem receipt_groups (h : Target) (s : State) (l : Label) (ms : List Message) (r pc) :
    groupsOf h (record s l ms r pc) = groupsOf h s ++ receipts h ms := by
  simp only [groupsOf,record,Protocol.choiceGroups,List.filterMap_append,receipts,
    List.filterMap_cons,List.filterMap_nil]
  congr 1
  generalize List.map (fun i => List.countP (fun m => m.fst == "选择") (project i ms))
    (h.map View.seat) = cs
  cases hc : cs.any (· != 0) <;> rfl

theorem allow_iff (h : Target) (s : State) (l : Label) (ms : List Message) (r pc) :
    CastFilter.allow (tests h s ms) = true ↔ fits h (record s l ms r pc) = true := by
  rw [CastFilter.allow_iff,fits,receipt_groups]
  simp [tests,List.all_eq_true,visible,record,List.flatMap_append]
  constructor
  · intro ok v i m
    exact ⟨(ok _ v i m).1 rfl,(ok _ v i m).2 rfl⟩
  · intro ok a v i m
    exact ⟨fun _ => (ok v i m).1,fun _ => (ok v i m).2⟩

theorem exact_effect {h s n l t} (e : execute Round.program s n l = .ok t) :
    keep h s n l.values = true ↔ fits h t = true := by
  obtain ⟨ms,m,r,pc,rfl⟩ := delta e
  simp only [keep,m]
  exact allow_iff ..

end Joint.EffectSupport
