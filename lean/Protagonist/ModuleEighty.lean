import Protagonist.ModuleEndTrace
import Protagonist.ModuleEvaluate

/-! 轮末第 80 点消息与实际授权正文的双向对应。展示状态与角色求值
    的快照是同一原状态，原消息求值没有前置改写。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  SlotRelation CastStage Real Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

def Reported (e : Section) (m : Msg) := ∃ r ∈ e.body, r.msg = m

structure AtEnd (root : State) (a : String) (e : Section)
    (u : State) (env : Row) (raw : V) (old : List Message) : Prop where
  reach : Reach Round.program root u
  pc : u.pc = pcAt "轮末"
  seat : a ∈ who
  post : e.start.post = Received u a
  eval : Rule.eval Round.program.library (view 80 u) env Round.finalMessages = .ok raw
  sent : messages raw = .ok old
  receipts : ∀ m : Msg, m.1 = "揭示" ∨ m.1 = "失败" →
    (Reported e m ↔ m ∈ Action.receipts a old)

variable {j : Lean.Json} {a : String} {root s t u : State} {e : Section}
  {q : Query} {v : Joint.View} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

theorem projected_iff {ms m} (relevant : Action.relevant m = true) :
    (∃ r ∈ slice s a ms, r.msg = m) ↔ m ∈ Action.receipts a ms := by
  rw [Action.receipts,List.mem_filter,and_iff_left relevant]
  constructor
  · rintro ⟨r,mem,rfl⟩
    obtain ⟨_,_,_,eq,rfl⟩ := (records_iff _ _ _ _).mp mem
    simp [eq]
  · intro mem
    obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
    exact ⟨_,(records_iff _ _ _ _).mpr ⟨_,_,_,eq,rfl⟩,rfl⟩

theorem actual_end (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (safe : Intact root)
    (mem : e ∈ (observed t q v).ends) :
    (e.exit = none ∧ e.has "失败" = false) ∨
    ∃ u env raw old, AtEnd root v.seat e u env raw old := by
  rcases end_section init reach safe mem with no|⟨u,y,xs,here,pc,seat,post,hop,all⟩
  · exact Or.inl no
  obtain ⟨l,n,_,_,_,ms,tr,norm,legal,sent,rfl⟩ := hop.used init here
  have eq := same_pc (tr.pc.symm.trans pc)
  have known := List.all_eq_true.mp end_nodes _ tr.mem
  have point := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp known).1).2
  simp only [eq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at point
  obtain ⟨env,mid,raw,old,_,_,h⟩ := from_step init here norm legal sent
  have read := h.read
  obtain ⟨_,w,put⟩ := h.before
  rw [List.isEmpty_iff.mp point.1.2] at w
  cases w
  change Except.ok (snapshot u) = _ at put
  cases put
  rw [point.1.1.1,sameE_eq point.2] at read
  refine Or.inr ⟨_,_,_,_,here,pc,seat,post,read,h.decoded,?_⟩
  intro m kind
  have relevant : Action.relevant m = true := by
    rcases kind with k|k <;> rw [Action.relevant,k] <;> rfl
  rw [← (Action.published h.decoded h.publish h.published v.seat).1,← projected_iff (s:=u) relevant]
  constructor
  · rintro ⟨x,body,rfl⟩
    exact ⟨x,(all x kind).mp body,rfl⟩
  · rintro ⟨x,body,rfl⟩
    exact ⟨x,(all x kind).mpr body,rfl⟩

theorem AtEnd.board (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    Board r g d u.now e.start.post (view 80 u) := by
  rw [h.post]
  refine board_at dec init h.reach h.pc (by decide) (by decide) h.seat ?_
  have available : boardKeys.all (fun k => (grant Round.program.schema 80 .now k).isSome) = true :=
    by decide +kernel
  intro k mem
  obtain ⟨ty,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp available k mem)
  exact window read

end Joint.ModuleSupport.Delta
