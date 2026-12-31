import Protagonist.FourthPosition
import Protagonist.FourthModule

namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : Session} {q : Query} {p : Plan} {v : Joint.View} {vs : Target}
  {j : Json} {root x : State} {ls : List Label} {cap i : Nat} {o : Origin}

/-! 把第四层的实际制作地址、当前授权和第五层选票合到一次真实 advance 中。
    令牌的快速读法与原串的精确终点分别陈述。 -/
variable {page : Recheck} {pos : StepReuse.Address} {n : Nat} {a : Address}

theorem AtWork.chosen (work : AtWork s page n t pos)
    (hf : page.turn % 3 ≠ 2) (origin : OnPage page j)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView s.plan.q.target x = true) :
    t.pick = .ticket (ticketAt s.plan.q page j pos) := by
  obtain ⟨_,h,plan,next⟩ := work
  rw [←plan] at init hit ⊢
  exact next.at_slot.2.trans (send hf
    ((all_origin (cap:=(axis page).cap) (i:=(axis page).page)
      h.issued next.at_slot.1 init run hit).mpr origin))

theorem AtWork.on_path (work : AtWork s page n t pos)
    (h : Ready s) (ok : s.reason = none) (c : EntryCoverage.Continuation s) :
    ∃ v rest, t.one = .ok v ∧ v.advance rest = .ok (c.state (n+1)) ∧
      c.spent (n+1) = n+1+rest := by
  obtain ⟨_,le,run⟩ := c.steps (h.live.2 ok) (n+1)
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,Session.advance_add,Session.advance_add,work.1] at run
  change (t.one.bind (fun w => w.advance 0)).bind (fun v => v.advance m) = _ at run
  cases step : t.one with
  | error => rw [step] at run;contradiction
  | ok v =>
    rw [step] at run
    exact ⟨v,m,rfl,run,eq⟩

theorem page_value (o : Origin) (a : Address) (hint : Bool)
    (low : hint = true → a.cap = 0) (got : (o.plan.family a.cap).get a.page = some j) :
    (whenAt a hint) % 3 ≠ 2 ∧ OnPage ⟨o,whenAt a hint⟩ j := by
  have both := scheduled_axis o a hint low
  refine ⟨both.1,?_⟩
  unfold OnPage
  rw [both.2,shared_layer]
  exact got

/-- 这一版的每个已有数值下标均由自己发票。 -/
theorem this_address (h : Ready s) (ok : s.reason = none) (all : WholeVersion s)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView s.plan.q.target x = true) (a : Address) (hint : Bool)
    (low : hint = true → a.cap = 0) (got : (s.plan.family a.cap).get a.page = some j) :
    let page := Recheck.mk s.origin (whenAt a hint)
    ∃ n t pos, AtWork s page n t pos ∧ t.pick = .ticket (ticketAt s.plan.q page j pos) := by
  obtain ⟨n,t,pos,work⟩ := scheduled_next h ok (all (whenAt a hint))
  obtain ⟨hf,value⟩ := page_value s.origin a hint low got
  exact ⟨n,t,pos,work,work.chosen hf value init run hit⟩

/-- 原有槽许可之前的每个真制作都能在同一计划找到原值，再按同版原位出队。
    没有调用通用文字枚举，没有以同键的另一写法补回。 -/
theorem plan_dispatch (h : Ready s) (ok : s.reason = none) (all : WholeVersion s)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView s.plan.q.target x = true)
    (original : InPlan s.plan cap j) (hint : Bool) (low : hint = true → cap = 0) :
    ∃ k, (s.plan.family cap).get k = some j ∧
      let page := Recheck.mk s.origin (whenAt ⟨cap,k⟩ hint)
      ∃ n t pos, AtWork s page n t pos ∧ t.pick = .ticket (ticketAt s.plan.q page j pos) := by
  obtain ⟨k,addr⟩ := real_plan h.issued original init run hit
  exact ⟨k,addr,this_address h ok all init run hit ⟨cap,k⟩ hint low addr⟩

/-- 位置落在某一真实 more 的批内。无论是否刚好在批界，出队及保存均发生在这条路上。 -/
def InBatch (s : Session) (c : EntryCoverage.Continuation s) (page : Recheck)
    (j u : Json) (root : State) :=
  ∃ n t pos, AtWork s page n t pos ∧
    Delivered t (ticketAt s.plan.q page j pos) u root ∧
    ∃ v rest, t.one = .ok v ∧ v.advance rest = .ok (c.state (n+1)) ∧
      c.spent (n+1) = n+1+rest

variable {wire : Json}

theorem every_position (h : Ready s) (ok : s.reason = none)
    (c : EntryCoverage.Continuation s) (offered : Scheduled s page)
    (hf : page.turn % 3 ≠ 2) (value : OnPage page j)
    (parse : Json.parse j.compress = .ok wire) (read : Casting.decode j = Casting.decode wire)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView s.plan.q.target x = true) :
    InBatch s c page j wire root := by
  obtain ⟨n,t,pos,work⟩ := scheduled_next h ok offered
  have picked := work.chosen hf value init run hit
  have start : Start t.plan.q wire root := by
    rw [work.2.2.1]
    exact (start_transfer h.issued read).mp init
  exact ⟨n,t,pos,work,work.2.1.execute picked parse start,work.on_path h ok c⟩

/-- 给定受限写法的逐字段等值，原史已包含正式解析成功。对 H/F 的同一
    JSON 而言，本版每个地址都在实际工作流中保存完整的逐史分割。 -/
theorem from_history {lines} (e : EntryCoverage.feed none lines = some s)
    (ok : s.reason = none) (all : WholeVersion s) (c : EntryCoverage.Continuation s)
    (read : ∀ u, Json.parse j.compress = .ok u → Casting.decode j = Casting.decode u)
    (history : OriginalHistory s.plan.q j.compress ls)
    (original : InPlan s.plan cap j) (hint : Bool) (low : hint = true → cap = 0) :
    (∃ k, (s.plan.family cap).get k = some j) ∧
    ∀ k, (s.plan.family cap).get k = some j →
      ∃ u r, InBatch s c ⟨s.origin,whenAt ⟨cap,k⟩ hint⟩ j u r := by
  have h := fed e
  obtain ⟨u,r,t,parse,init,run,hit⟩ := history
  have same := read u parse
  have start := (start_transfer h.issued same).mpr init
  refine ⟨real_plan h.issued original start run hit,?_⟩
  intro k got
  obtain ⟨hf,value⟩ := page_value s.origin ⟨cap,k⟩ hint low got
  exact ⟨u,r,every_position h ok c (all _) hf value parse same start run hit⟩

end Joint.Fourth
