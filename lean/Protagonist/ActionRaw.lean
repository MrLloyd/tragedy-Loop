import Protagonist.ActionProjection
import Protagonist.Stages

/-! 正规化以后，先用原输入因子与授权回执做必要性检查。每个位置保持原次序、重数。
    不执行出口、正式写入或发布。失败仍交给原步，不能把错误当作排除证据。 -/
namespace Joint.Action
open Rule Rule.Machine Rule.Space Rule.Space.Cost

structure Horizon where
  seats : List String
  pending : List (List Msg × List Nat)

def prepare (h : Target) (s : State) : Horizon :=
  let used := (groupsOf h s).length
  ⟨h.map Joint.View.seat,h.map fun v =>
    ((v.msgs.drop (visible s v.seat).length).filter relevant,v.counts.drop used)⟩

def group (ids : List String) (ms : List Message) :=
  let counts := ids.map fun i => arity i ms
  if counts.any (· != 0) then [counts] else []

/-- 所有授权列共同决定是否消耗一组。任何无回执席的 0 都在本组原位。 -/
def agrees (x : Horizon) (ms : List Message) : Bool :=
  let groups := group x.seats ms
  (x.seats.zip x.pending).zipIdx.all fun ((i,(msgs,counts)),k) =>
    decide (receipts i ms <+: msgs ∧ groupColumn groups k <+: counts)

private theorem suffix {α : Type} {xs ys zs : List α} (h : xs ++ ys <+: zs) :
    ys <+: zs.drop xs.length := by
  obtain ⟨rest,rfl⟩ := h
  rw [List.append_assoc,List.drop_left]
  exact List.prefix_append _ _

private theorem group_record (h : Target) (s : State) (l ms row pc) :
    groupsOf h (record s l ms row pc) = groupsOf h s ++ group (h.map Joint.View.seat) ms := by
  simp only [groupsOf,record,Rule.Protocol.choiceGroups,List.filterMap_append,
    List.filterMap_cons,List.filterMap_nil,group,arity]
  split <;> rename_i e <;> split at e <;> (try contradiction)
  all_goals cases e <;> first | rw [if_neg (by assumption)] | rw [if_pos (by assumption)]

theorem agrees_of_record {h s l ms row pc}
    (fit : fits h (record s l ms row pc) = true) :
    agrees (prepare h s) ms = true := by
  unfold fits at fit
  rw [group_record] at fit
  apply List.all_eq_true.mpr
  intro entry member
  simp only [prepare,List.zip_map',List.zipIdx_map,List.mem_map] at member
  obtain ⟨⟨v,k⟩,seen,rfl⟩ := member
  obtain ⟨msgs,counts⟩ := of_decide_eq_true (List.all_eq_true.mp fit (v,k) seen)
  rw [visible_record] at msgs
  rw [groupColumn,List.map_append] at counts
  have rem := suffix counts
  rw [List.length_map] at rem
  exact decide_eq_true ⟨List.IsPrefix.filter relevant (suffix msgs),rem⟩

theorem agrees_of_published {x snap raw wire prior full}
    (pre : messages raw = .ok prior)
    (post : eval Round.program.library snap [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok full) (fit : agrees x full = true) : agrees x prior = true := by
  have same : group x.seats full = group x.seats prior := by
    unfold group
    simp only [(published pre post dec _).2]
  unfold agrees at fit ⊢
  simp only [same,(published pre post dec _).1] at fit
  exact fit

/-- 只取正规输入绑定、旧态同时前置写和中盘的原消息根。 -/
def raw (s : State) (n : Normal) (vs : List V) : Result (List Message) := do
  let p := Round.program
  let env := (← bindValues n.binding vs) ++ n.env
  let before := snapshot s
  let prep ← Safety.writesAt p n.node before env n.node.effect.pre
  let mid ← install p.schema n.node.point before prep
  messages (← eval p.library (restrict p.schema n.node.point mid) env n.node.effect.messages)

def supports (x : Horizon) (s : State) (n : Normal) (vs : List V) : Bool :=
  match raw s n vs with
  | .error _ => true
  | .ok ms => agrees x ms

def keep (h : Target) (s : State) (n : Normal) (vs : List V) : Bool :=
  supports (prepare h s) s n vs

theorem keep_execute {h s n l t}
    (e : execute Round.program s n l = .ok t) (f : fits h t = true) :
    keep h s n l.values = true := by
  unfold execute at e
  obtain ⟨env,binding,e⟩ := ok_bind e
  obtain ⟨⟨r,u⟩,patch,e⟩ := ok_bind e
  obtain ⟨_,_,e⟩ := ok_bind e
  obtain ⟨⟨_,_⟩,_,e⟩ := ok_bind e
  obtain ⟨pc,_,e⟩ := ok_bind e
  obtain ⟨wire,post,e⟩ := ok_bind e
  obtain ⟨ms,dec,e⟩ := ok_bind e
  cases e
  unfold executePatch at patch
  obtain ⟨a,prep,patch⟩ := ok_bind patch
  obtain ⟨b,mid,patch⟩ := ok_bind patch
  obtain ⟨v,read,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  cases patch
  have eq : raw s n l.values = messages r := by
    simp only [Safety.writesAt,Bind.bind,Except.bind,Pure.pure,Except.pure] at prep
    simp only [raw,binding,Safety.writesAt,prep,mid,read,Bind.bind,Except.bind,Pure.pure,Except.pure]
  unfold keep supports
  rw [eq]
  cases pre : messages r with
  | error => rfl
  | ok xs => exact agrees_of_published pre post dec (agrees_of_record f)

end Joint.Action
