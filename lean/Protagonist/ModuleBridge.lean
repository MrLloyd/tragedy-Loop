import Protagonist.ModuleReadProof
import Protagonist.Projection
import Protagonist.EffectSupport

/-! 由实际 step 步序定位本模块的每个读取，保留同批位置和已收前缀。
    这里的见证是原始状态、标签、发布结果和续段，不靠候选生成器构造路径。 -/
namespace Joint.ModuleSupport
open Rule Machine

theorem records_append (b : Panel) (i : Nat) (xs ys : List Msg) :
    records b i (xs ++ ys) = records b i xs ++
      records (xs.foldl Panel.step b) (i+xs.length) ys := by
  induction xs generalizing b i with
  | nil => simp [records]
  | cons m xs ih =>
    simp only [List.cons_append,records,ih,List.foldl_cons,List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

def slice (s : State) (a : String) (ms : List Machine.Message) :=
  let pre := visible s a
  records (pre.foldl Panel.step {}) pre.length ((project a ms).map canon)

theorem record_delta {s n l t} (stepOK : execute Round.program s n l = .ok t)
    (a : String) :
    ∃ ms, EffectSupport.published s n l.values = .ok ms ∧
      records {} 0 (visible t a) = records {} 0 (visible s a) ++ slice s a ms := by
  obtain ⟨ms,h,_,_,rfl⟩ := EffectSupport.delta stepOK
  refine ⟨ms,h,?_⟩
  simp only [visible_record,records_append,Nat.zero_add,slice]

def ActualRead (root t : State) (a : String) (r : Read) : Prop :=
  ∃ s u n l ms,
    Reach Round.program root s ∧ normalize Round.program s = .ok (some n) ∧
    l ∈ n.labels ∧ execute Round.program s n l = .ok u ∧
    EffectSupport.published s n l.values = .ok ms ∧
    r ∈ slice s a ms ∧ Reach Round.program u t

theorem active_reads {root t : State} (blank : root.log = [])
    (history : Reach Round.program root t) (a : String) (r : Read) :
    r ∈ records {} 0 (visible t a) ↔ ActualRead root t a r := by
  constructor
  · induction history with
    | initial => simp [visible,blank,records]
    | @extend s t l path last ih =>
      obtain ⟨n,norm,label,ran⟩ := edge_iff.mp last
      obtain ⟨ms,out,changed⟩ := record_delta ran a
      rw [changed,List.mem_append]
      rintro (old|fresh)
      · obtain ⟨v,w,j,k,x,h,g,f,e,d,m,reach⟩ := ih old
        exact ⟨v,w,j,k,x,h,g,f,e,d,m,.extend reach last⟩
      · exact ⟨s,t,n,l,ms,path,norm,label,ran,out,fresh,.initial⟩
  · rintro ⟨s,u,n,l,ms,_,_,_,ran,out,mem,tail⟩
    obtain ⟨xs,out',step⟩ := record_delta ran a
    rw [out] at out'
    cases out'
    have start : r ∈ records {} 0 (visible u a) := step.symm ▸ List.mem_append_right _ mem
    clear history blank
    induction tail with
    | initial => exact start
    | extend _ e ih =>
      obtain ⟨m,h⟩ := visible_step a e
      rw [← h,records_append]
      exact List.mem_append_left _ ih

def Reads (c : Context) (r : Read) : Prop :=
  r ∈ c.notifications ∨
  ∃ z ∈ c.events ++ c.ends ++ c.starts, r = z.start ∨ r ∈ z.body ∨ z.exit = some r

theorem section_origin {test xs z r}
    (member : z ∈ sections test xs)
    (atPoint : r = z.start ∨ r ∈ z.body ∨ z.exit = some r) : r ∈ xs := by
  obtain ⟨pre,u,tail,rfl,_,rfl⟩ := (sections_iff _ _ _).mp member
  apply List.mem_append_right
  rcases atPoint with h|h|h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons_of_mem _ ((List.takeWhile_prefix ..).subset h)
  · exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h)

theorem authorized_reads {q : Query} {s : State} {v : Joint.View} {vs : List Joint.View}
    (cols : q.target = v :: vs) (hit : exactView q.target s = true) {r : Read}
    (used : Reads (prepare q) r) : r ∈ records {} 0 (visible s v.seat) := by
  rw [prepare_of_exact cols hit] at used
  let xs := if q.header.m == "FS" then [] else visible s v.seat
  have inside : r ∈ records {} 0 xs := by
    rcases used with h | ⟨z,mem,atPt⟩
    · exact (List.mem_filter.mp h).1
    · rcases List.mem_append.mp mem with m|m
      · rcases List.mem_append.mp m with m|m
        · exact section_origin (test := fun t => t.kind == "事件") m atPt
        · exact section_origin (test := fun t => t.changed && t.post.phase == "轮末") m atPt
      · exact section_origin (test := fun t => t.changed && t.post.phase == "轮初") m atPt
  unfold xs at inside
  split at inside
  · contradiction
  · exact inside

/-- 原始重放中每一个模块读点都来自原始输入的一条合法整边。
    其局部坐标使用前缀盘和同批实际位置，且同一条边通过逐席发布及选择组。 -/
theorem replay_reads {q : Query} {root t : State} {v : Joint.View} {vs : Target}
    {j : Lean.Json} {ls : List Label} (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) {r : Read} (used : Reads (prepare q) r) :
    ∃ s u n l ms,
      Reach Round.program root s ∧ normalize Round.program s = .ok (some n) ∧
      l ∈ n.labels ∧ execute Round.program s n l = .ok u ∧
      EffectSupport.published s n l.values = .ok ms ∧ r ∈ slice s v.seat ms ∧
      Reach Round.program u t ∧ EffectSupport.keep q.target s n l.values = true := by
  have empty : root.log = [] := by
    have eq := restore_path init (show replay Round.program root [] = .ok root from rfl)
    simpa using eq
  have actual := (active_reads empty (replay_reach run) _ _).mp (authorized_reads cols hit used)
  obtain ⟨s,u,n,l,ms,prev,norm,legal,ran,out,mem,next⟩ := actual
  obtain ⟨_,future⟩ := reach_replay next
  exact ⟨s,u,n,l,ms,prev,norm,legal,ran,out,mem,next,
    (EffectSupport.exact_effect ran).mpr (fits_of_replay future hit)⟩

end Joint.ModuleSupport
