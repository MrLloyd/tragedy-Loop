import Protagonist.FourthDispatch
import Protagonist.ModuleJsonTransfer

namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : Session} {q : Query} {p : Plan} {v : Joint.View} {vs : Target}
  {j : Json} {root x : State} {ls : List Label} {cap i : Nat} {o : Origin}


open ScheduleProtocol
/-- t 是版本开头第一批的返回会话，s 是该批真正使用的起点。 -/
structure Opening (s t : Session) (paid : Nat) : Prop where
  source : Ready s
  all : WholeVersion s
  normal : s.reason = none
  run : ∃ reply, s.run paid = .ok (t,reply)

variable {paid : Nat}

theorem Opening.of_run (h : Ready s) (all : WholeVersion s)
    (ok : t.reason = none) {r} (run : s.run paid = .ok (t,r)) : Opening s t paid := by
  refine ⟨h,all,?_,r,run⟩
  cases e : s.reason with
  | none => rfl
  | some why =>
    simp only [Session.run,e,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
    rw [run.1,ok] at e
    contradiction

theorem accepted_start {lines line}
    (received : (request (EntryCoverage.feed none lines) line).1 = some t)
    (ok : t.reason = none) :
    (∃ old, EntryCoverage.feed none lines = some old ∧ old.version = t.version) ∨
    ∃ s paid, Opening s t paid := by
  cases parsed : Json.parse line with
  | error =>
    exact .inl ⟨t,by simpa [request,parsed,Bind.bind,Except.bind,reject] using received,rfl⟩
  | ok j =>
    have ch := request_change (m:=EntryCoverage.feed none lines) parsed
    rw [received] at ch
    generalize mem : EntryCoverage.feed none lines = m at ch
    cases ch with
    | kept => exact .inl ⟨t,rfl,rfl⟩
    | recorded a q old => exact .inl ⟨_,old,rfl⟩
    | more a _ n reply old _ _ run =>
      have h := fed (mem.trans old)
      cases e : a.reason with
      | none => exact .inl ⟨_,old,(run_covered (h.live.2 e) run).2.2.1.symm⟩
      | some why =>
        simp only [Session.run,e,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at run
        exact .inl ⟨_,old,congrArg Session.version run.1⟩
    | opened a _ _ _ f _ _ _ run =>
      exact .inr ⟨_,_,Opening.of_run ⟨EntrySources.fresh f,EntryCoverage.fresh f⟩
        (whole_fresh f) ok run⟩
    | append a _ _ _ _ _ old f _ _ _ res run =>
      exact .inr ⟨_,_,Opening.of_run ((fed (mem.trans old)).append f res)
        (whole_resumed res) ok run⟩

theorem Opening.batch (b : Opening s t paid) :
    s.advance paid = .ok t ∧ t.Covered ∧ t.plan = s.plan := by
  obtain ⟨r,run⟩ := b.run
  obtain ⟨post,eq,_⟩ := run_covered (b.source.live.2 b.normal) run
  exact ⟨by rw [← run_steps b.normal,run];rfl,post,eq⟩

theorem Opening.along (b : Opening s t paid)
    (c : EntryCoverage.Continuation t) {v : Session} {n} (before : s.advance n = .ok v) :
    ∃ next rest, v.one = .ok next ∧ next.advance rest = .ok (c.state (n+1)) ∧
      paid + c.spent (n+1) = n+1+rest := by
  obtain ⟨first,post,_⟩ := b.batch
  obtain ⟨_,le,last⟩ := c.steps post (n+1)
  have run : s.advance (paid + c.spent (n+1)) = .ok (c.state (n+1)) := by
    rw [advance_add,first]
    exact last
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ paid + c.spent (n+1) by omega)
  rw [eq,advance_add,advance_add,before] at run
  change (v.one.bind (fun w => w.advance 0)).bind (fun w => w.advance m) = _ at run
  cases step : v.one with
  | error => rw [step] at run;contradiction
  | ok w =>
    rw [step] at run
    exact ⟨w,m,rfl,run,eq⟩

theorem InPlan.wire (original : InPlan p cap j) :
    Wire.Fragment 5 j ∧ Casting.decode j = Casting.decode (Wire.ordered j) := by
  obtain ⟨_,addr⟩ := original
  unfold assemble Family.interleave at addr
  obtain ⟨_,idx,value,_,_⟩ := weave_at addr
  obtain ⟨r,_,inList⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_of_getElem? idx)).1
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp inList
  let b : SlotRelation.Input := ⟨r,a,allowAll⟩
  obtain ⟨d,dec,rfl⟩ := decode_address (g:=b) value
  exact ⟨Wire.Fragment.generated dec,Wire.same dec⟩

theorem InPlan.fragment (original : InPlan p cap j) : Wire.Fragment 5 j :=
  original.wire.1

theorem InPlan.readback (original : InPlan p cap j) :
    Casting.decode j = Casting.decode (Wire.ordered j) := original.wire.2

/-- 从版本首批之前的原制作地址到真实批内的一次执行。首批本身也计入，
    即使下标落在第一次 more 以前也不需要重新开局。 -/
theorem Opening.dispatch (b : Opening s t paid) (c : EntryCoverage.Continuation t)
    (original : InPlan t.plan cap j) (hint : Bool) (low : hint = true → cap = 0)
    (parsed : Json.parse j.compress = .ok (Wire.ordered j))
    (history : OriginalHistory t.plan.q j.compress ls) :
    ∃ k, (s.plan.family cap).get k = some j ∧
      let page := Recheck.mk s.origin (whenAt ⟨cap,k⟩ hint)
      ∃ n v pos r, AtWork s page n v pos ∧
        Delivered v (ticketAt s.plan.q page j pos) (Wire.ordered j) r ∧
        ∃ next rest, v.one = .ok next ∧ next.advance rest = .ok (c.state (n+1)) ∧
          paid + c.spent (n+1) = n+1+rest := by
  rw [b.batch.2.2] at original history
  have read := original.readback
  obtain ⟨r,x,init,run,hit⟩ := (original_wire b.source.issued parsed read).mp history
  obtain ⟨k,got,n,v,pos,work,pick⟩ :=
    plan_dispatch b.source b.normal b.all init run hit original hint low
  have start : Start v.plan.q (Wire.ordered j) r := by
    rw [work.2.2.1]
    exact (start_transfer b.source.issued read).mp init
  exact ⟨k,got,n,v,pos,r,work,work.2.1.execute pick parsed start,b.along c work.1⟩

theorem previous_plan (h : Ready s) (atOrigin : Revisit s o)
    (original : InPlan o.plan cap j)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView s.plan.q.target x = true) :
    ∃ k, (o.plan.family cap).get k = some j := by
  obtain ⟨v,vs,cols,seat⟩ := h.issued.first
  rcases atOrigin.built h.issued with ⟨q,made⟩|empty
  · have pre := atOrigin.prefix_of h.issued
    rw [(plan_fields made).2] at pre
    exact (earlier_address made cols seat init run hit pre).mp original
  · obtain ⟨_,got⟩ := original
    unfold assemble Family.interleave at got
    obtain ⟨_,idx,_⟩ := weave_at got
    obtain ⟨_,_,pos⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_of_getElem? idx)).1
    simp [empty] at pos

variable {page : Recheck} {old fresh : Session}

/-- 版本确实前进的追加保留该次请求的额度和恢复起点。 -/
theorem accepted_append {lines line req}
    (mem : EntryCoverage.feed none lines = some old)
    (parsed : Json.parse line = .ok req)
    (op : req.getObjValAs? String "op" = .ok "append")
    (amount : req.getObjValAs? Nat "work" = .ok paid)
    (received : (request (some old) line).1 = some t)
    (changed : old.version ≠ t.version) (ok : t.reason = none) :
    ∃ fresh s, old.resume fresh = .ok s ∧ Opening s t paid := by
  have ch := request_change (some old) parsed
  rw [received] at ch
  cases ch with
  | kept => exact False.elim (changed rfl)
  | recorded a q eq =>
    cases eq
    exact False.elim (changed rfl)
  | more _ _ _ _ _ other => simp [op] at other
  | opened _ _ _ _ _ other => simp [op] at other
  | append _ _ _ _ _ _ eq f _ count _ res run =>
    cases eq
    cases Except.ok.inj (amount.symm.trans count)
    exact ⟨_,_,res,Opening.of_run ((fed mem).append f res) (whole_resumed res) ok run⟩

/-- 对同值重复出现的恢复项也逐下标计费。 -/
theorem Opening.indexed (b : Opening s t paid) (atIndex : s.recovery[i]? = some page) :
    ∃ v pos, AtWork s page (s.prior.length + i) v pos := by
  obtain ⟨v,run,next,_,plan⟩ := b.source.inside b.normal (s.prior.length + i)
  refine ⟨v,_,run,next,plan,head_of_pending ?_⟩
  rw [(advance_paid run).pending,List.getElem?_drop,Nat.add_zero]
  exact pending_head s _ _ atIndex

theorem Opening.old_page (b : Opening s t paid) (c : EntryCoverage.Continuation t)
    (res : old.resume fresh = .ok s)
    (held : (∃ d ∈ old.table.deferred, d.page = page) ∨ page ∈ old.recovery)
    (hf : page.turn % 3 ≠ 2) (value : OnPage page j)
    (history : OriginalHistory t.plan.q j.compress ls) :
    ∃ n v pos, AtWork s page n v pos ∧
      (∃ next rest, v.one = .ok next ∧ next.advance rest = .ok (c.state (n+1)) ∧
        paid + c.spent (n+1) = n+1+rest) ∧
      (∃ u r, Delivered v (ticketAt v.plan.q page j pos) u r) ∨
      AtWork s page n v pos ∧ Wire.Fragment 5 j ∧
        Json.parse j.compress ≠ .ok (Wire.ordered j) ∧
        ∃ u x y, Json.parse j.compress = .ok u ∧ Casting.decode j = .ok x ∧
          Casting.decode u = .ok y ∧ ∃ k ∈ Wire.keys, x.lookup k ≠ y.lookup k := by
  obtain ⟨n,v,pos,work⟩ := scheduled_next b.source b.normal (.inl (resume_old res held))
  rw [b.batch.2.2,←work.2.2.1] at history
  refine ⟨n,v,pos,?_⟩
  by_cases pick : v.pick = .ticket (ticketAt v.plan.q page j pos)
  · obtain ⟨u,r,_,_,sent,_⟩ := work.2.1.picked_history pick history
    exact .inl ⟨work,b.along c work.1,u,r,sent⟩
  exact .inr ⟨work,work.2.1.missed_page work.2.2.2 hf value history pick⟩

theorem Opening.recovered (b : Opening s t paid) (c : EntryCoverage.Continuation t)
    (atIndex : s.recovery[i]? = some page)
    (hf : page.turn % 3 ≠ 2) (value : OnPage page j)
    (parsed : Json.parse j.compress = .ok (Wire.ordered j))
    (history : OriginalHistory t.plan.q j.compress ls) :
    let n := s.prior.length + i
    ∃ v pos r, AtWork s page n v pos ∧
      Delivered v (ticketAt v.plan.q page j pos) (Wire.ordered j) r ∧
      ∃ next rest, v.one = .ok next ∧ next.advance rest = .ok (c.state (n+1)) ∧
        paid + c.spent (n+1) = n+1+rest := by
  obtain ⟨v,pos,work⟩ := b.indexed atIndex
  rw [b.batch.2.2,←work.2.2.1] at history
  obtain ⟨r,sent⟩ := work.2.1.ordered_page work.2.2.2 hf value parsed history
  exact ⟨v,pos,r,work,sent,b.along c work.1⟩

theorem Opening.recovered_raw (b : Opening s t paid) (c : EntryCoverage.Continuation t)
    (atIndex : s.recovery[i]? = some page) (raw : page.turn % 3 = 2)
    (history : OriginalHistory t.plan.q
      (writing (diagonal (diagonal (page.turn / 3)).cap).cap (diagonal (page.turn / 3)).page) ls) :
    let n := s.prior.length + i
    ∃ v pos u r, AtWork s page n v pos ∧ Delivered v (rawTicket page pos) u r ∧
      ∃ next rest, v.one = .ok next ∧ next.advance rest = .ok (c.state (n+1)) ∧
        paid + c.spent (n+1) = n+1+rest := by
  obtain ⟨v,pos,work⟩ := b.indexed atIndex
  rw [b.batch.2.2,←work.2.2.1] at history
  obtain ⟨u,r,_,parse,init,_⟩ := history
  exact ⟨v,pos,u,r,work,work.2.1.original work.2.2.2 raw parse init,b.along c work.1⟩

end Joint.Fourth
