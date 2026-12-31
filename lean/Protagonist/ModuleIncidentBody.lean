import Protagonist.ModuleIncidentPhase

/-! 事件正文任意点沿原历史回溯。首批后缀、中段完整步和换相前缀分开，终点可在任意已发布步。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}


def From301 (d : Digits) (root : State) (a : String) (e : Section) (x : State) :=
  ∃ s u n l ms env mid raw old post wire rows,
    Announcement d root u a e s u n l ms env mid raw old post wire ∧
    Trace a u x rows ∧ Unchanged rows

def Frame (d : Digits) (root : State) (a : String) (e : Section) (s : State) (n : Normal) :=
  n.node.point = 301 ∨ From301 d root a e s

theorem fresh (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (init : Flow.beginGame program extra j = .ok root) : Within root u :=
  ⟨.extend h.pre (edge_iff.mpr ⟨_,h.norm,h.legal,h.edge⟩),(announced h init).2.1,(announced h init).2.2⟩

theorem From301.within (h : From301 d root a e x)
    (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) : Within root x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,path,ok⟩ := h
  exact (fresh head init).last init safe head.seat path ok

theorem Frame.point (f : Frame d root a e s n)
    (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (act : ActualStep s u n l ms) : n.node.point ∈ points := by
  rcases f with entry | after
  · rw [entry];decide
  exact ((after.within init safe).step init act).2.2.1

theorem extend_reach (x : Reach program root s) (y : Reach program s t) : Reach program root t := by
  induction y with
  | initial => exact x
  | extend _ edge ih => exact .extend ih edge

/-- 已经收到原步的非空前缀，就可以在该前缀内取到原步的左盘。 -/
theorem prefix_board (eq : pre ++ tail = slice s a ms) (hit : r ∈ pre) :
    ∃ row ∈ pre, row.index ≤ r.index ∧ row.prior = Received s a := by
  cases pre with
  | nil => contradiction
  | cons row rest =>
    have part : r ∈ slice s a ms := eq ▸ List.mem_append_left _ hit
    obtain ⟨before,_,_,_,rfl⟩ := (records_iff ..).mp part
    unfold slice at eq
    cases read : (project a ms).map canon with
    | nil => rw [read,records] at eq;contradiction
    | cons x xs =>
      rw [read,records] at eq
      cases (List.cons.inj eq).1
      exact ⟨_,.head _,Nat.le_add_right _ _,rfl⟩

theorem rewind_initial (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) :
    ∃ s u n l ms, Reach program root s ∧ ActualStep s u n l ms ∧ r ∈ slice s v.seat ms ∧
      Reach program u t ∧ v.seat ∈ who ∧ Frame d root v.seat e s n ∧
      (n.node.point = 311 → ∃ row ∈ e.body, row.index ≤ r.index ∧ row.prior = Received s v.seat) := by
  obtain ⟨s,u,x,pre,tail,middle,late,n,l,ms,env,mid,raw,old,post,wire,h,head,rows,_⟩ :=
    event_section init dec reach mem
  have rest : Reach program x t := by
    rcases h.ending with ⟨_,_,rfl⟩|⟨_,_,_,_,hop,endAt,_⟩
    · exact .initial
    obtain ⟨_,edge⟩ := hop.real
    exact extend_reach (.extend .initial edge) endAt
  have ok : Unchanged middle := by
    intro y m
    exact h.stable _ (by rw [h.body];exact List.mem_append_left _ (List.mem_append_right _ m))
  rw [h.body,List.mem_append,List.mem_append] at inside
  rcases inside with (here|here)|here
  · refine ⟨s,u,n,l,ms,h.pre,⟨head.norm,head.legal,head.edge,head.sent⟩,
      rows ▸ (by simp [here]),extend_reach h.walk.reach rest,h.seat,.inl head.point,?_⟩
    intro pt; rw [head.point] at pt; contradiction
  · obtain ⟨xs,ys,eq⟩ := List.append_of_mem here
    obtain ⟨w,z,line,more,left,right,prefixRows,hop,after,cut,back⟩ := h.walk.cut eq
    obtain ⟨n,l,ms,norm,lab,ran,sent,read⟩ := hop.ran
    have stable : Unchanged line := by
      intro y m
      exact ok _ (by rw [eq,cut];exact List.mem_append_left _ (List.mem_append_left _ m))
    refine ⟨w,z,n,l,ms,prefixRows.after h.after,⟨norm,lab,ran,sent⟩,
      read ▸ (by simp),extend_reach after.reach rest,h.seat,
      .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,prefixRows,stable⟩,?_⟩
    intro _
    obtain ⟨row,hit,le,prior⟩ := prefix_board (tail:=[]) (by rw [List.append_nil];exact read :
      (left ++ r :: right) ++ [] = slice w v.seat ms) (r:=r) (by simp)
    refine ⟨_,?_,le,prior⟩
    rw [h.body,eq,cut,back]
    simp only [List.mem_append,List.mem_cons] at hit ⊢
    rcases hit with m|m|m
    · exact .inl (.inr (.inl (.inr m)))
    · exact .inl (.inr (.inr (.inl m)))
    exact .inl (.inr (.inr (.inr (.inl m))))
  · rcases h.ending with ⟨_,rfl,_⟩|⟨out,y,rest,_,hop,reach,_⟩
    · contradiction
    obtain ⟨n,l,ms,norm,lab,ran,sent,read⟩ := hop.ran
    refine ⟨x,y,n,l,ms,h.endAt,⟨norm,lab,ran,sent⟩,read ▸ (by simp [here]),reach,h.seat,
      .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,h.walk,ok⟩,?_⟩
    intro _
    obtain ⟨row,hit,le,prior⟩ := prefix_board read here
    exact ⟨_,by rw [h.body];exact List.mem_append_right _ hit,le,prior⟩

theorem rewind (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) :
    ∃ s u n l ms, Reach program root s ∧ ActualStep s u n l ms ∧ r ∈ slice s v.seat ms ∧
      Reach program u t ∧ v.seat ∈ who ∧ Frame d root v.seat e s n := by
  obtain ⟨s,u,n,l,ms,pre,act,pos,endAt,seat,f,_⟩ := rewind_initial init dec reach mem inside
  exact ⟨_,_,_,_,_,pre,act,pos,endAt,seat,f⟩

theorem from_body (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) (kind : r.kind = "盘面") :
    ∃ s u n l ms, Reach program root s ∧ ActualStep s u n l ms ∧ r.prior = Received s v.seat ∧
      r.post = Received u v.seat ∧ n.node.point ∈ points ∧ Frame d root v.seat e s n := by
  obtain ⟨s,u,n,l,ms,pre,act,pos,_,seat,f⟩ := rewind init dec reach mem inside
  have safe := intact_origin dec init
  have seen := seen_panel init.1 pre act.norm act.lab act.ran act.sent seat safe pos kind
  exact ⟨_,_,_,_,_,pre,act,seen.before,seen.after,Frame.point f init.1 safe act,f⟩

theorem panel (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events) :
    ∀ r ∈ e.body, r.kind = "盘面" → ∃ s u n l ms, Reach program root s ∧ ActualStep s u n l ms ∧
      r.prior = Received s v.seat ∧ r.post = Received u v.seat ∧ n.node.point ∈ points := by
  intro r inside kind
  obtain ⟨_,_,_,_,_,pre,act,one,two,pt,_⟩ := from_body init dec reach mem inside kind
  exact ⟨_,_,_,_,_,pre,act,one,two,pt⟩

end Joint.ModuleSupport.Origin.Incident
