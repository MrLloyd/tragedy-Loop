import Protagonist.ModuleEndWire
import Protagonist.ModuleOriginsEvent

/-! 实际收到的亲友与失败结果，绑定同一 80 号点、同一轮末盘。
    发过失败且没有主人公死亡时抑制重复公告，其余仍按真实 G9 计算。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 21000
set_option maxHeartbeats 1600000

variable {a : String} {root u t : State} {e : Section} {v : Joint.View}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

theorem AtEnd.lines (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    ∃ ys : List String, ∃ rest, old = ys.map friendWire ++ rest ∧
      (∀ b, b ∈ ys ↔ b ∈ e.start.post.dead ∧ isFriend r g d e.start.post b = true) ∧
      (∀ m ∈ rest, m = failureWire ∨ m.kind = "轮末失败依据") ∧
      (failureWire ∈ rest ↔ hasCause u env ∧ priorLoss u.now = false) := by
  obtain ⟨ys,read,mem⟩ := h.dead_names dec init
  obtain ⟨x,y,xs,ms,left,right,first,last,eq⟩ := cat_decode (a:=friends) (b:=reasons) h.eval h.sent
  cases Except.ok.inj (left.symm.trans (friends_sent read))
  cases Except.ok.inj (first.symm.trans (friends_wire ys))
  exact ⟨ys,_,eq,mem,reason_wire (h.board dec init).full right last⟩

theorem wire_receipt {m : Msg} (ok : Action.relevant m = true) :
    m ∈ Action.receipts a old ↔
      ∃ x ∈ old, a ∈ x.audience ∧ canon (x.kind,x.args) = m := by
  simp only [Action.receipts,List.mem_filter,ok,and_true,project,List.mem_map,
    List.contains_iff_mem]
  constructor
  · rintro ⟨_,⟨x,⟨mem,seat⟩,rfl⟩,eq⟩
    exact ⟨x,mem,seat,eq⟩
  · rintro ⟨x,mem,seat,eq⟩
    exact ⟨_,⟨x,⟨mem,seat⟩,rfl⟩,eq⟩

theorem AtEnd.revealed (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (b : String) :
    Reported e ("揭示",[b,"亲友"]) ↔
      b ∈ e.start.post.dead ∧ isFriend r g d e.start.post b = true := by
  obtain ⟨ys,rest,eq,mem,only,_⟩ := h.lines dec init
  rw [h.receipts _ (.inl rfl),wire_receipt (by rfl),eq,← mem]
  constructor
  · rintro ⟨x,m,_,same⟩
    rcases List.mem_append.mp m with hit|reason
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
      change ("揭示",[z,"亲友"]) = ("揭示",[b,"亲友"]) at same
      cases same;exact hz
    · have key : x.kind = "揭示" := congrArg Prod.fst same
      rcases only x reason with rfl|k
      · contradiction
      · rw [key] at k;contradiction
  · intro inside
    exact ⟨friendWire b,List.mem_append_left _ (List.mem_map_of_mem inside),h.seat,rfl⟩

theorem AtEnd.failed (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    e.has "失败" = true ↔ hasCause u env ∧ priorLoss u.now = false := by
  obtain ⟨ys,rest,eq,_,only,report⟩ := h.lines dec init
  rw [← report,Section.has,List.any_eq_true]
  constructor
  · rintro ⟨row,m,kind⟩
    have tag : row.msg.1 = "失败" := beq_iff_eq.mp kind
    have relevant : Action.relevant row.msg = true := by rw [Action.relevant,tag];rfl
    have sent := (h.receipts _ (.inr tag)).mp ⟨_,m,rfl⟩
    rw [wire_receipt relevant,eq] at sent
    obtain ⟨x,mem,_,same⟩ := sent
    have key : x.kind = "失败" := (congrArg Prod.fst same).trans tag
    rcases List.mem_append.mp mem with hit|reason
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      exact False.elim ((by decide : "揭示" ≠ "失败") key)
    · rcases only _ reason with rfl|k
      · exact reason
      · rw [key] at k;contradiction
  · intro hit
    have sent : Reported e ("失败",[]) := by
      rw [h.receipts _ (.inr rfl),wire_receipt (by rfl),eq]
      exact ⟨failureWire,List.mem_append_right _ hit,h.seat,rfl⟩
    obtain ⟨row,m,same⟩ := sent
    exact ⟨_,m,by rw [Read.kind,same];rfl⟩

theorem AtEnd.friends (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    FriendsOK (exactScope r g d) e := by
  unfold FriendsOK
  split
  · trivial
  intro b dead
  have valid := ((h.board dec init).sites.listed dec init h.reach).2 _ dead
  rw [at_slot (cast dec init) valid,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  have eq := h.revealed dec init b
  simpa [Reported,isFriend,dead] using eq.symm

theorem real_end (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).ends) :
    FriendsOK (exactScope r g d) e ∧
    ((e.exit = none ∧ e.has "失败" = false) ∨
      ∃ u env raw old, AtEnd root v.seat e u env raw old ∧
        (e.has "失败" = true ↔ hasCause u env ∧ priorLoss u.now = false)) := by
  rcases actual_end init.1 reach (intact_origin dec init) mem with skip|⟨_,_,_,_,h⟩
  · exact ⟨by simp [FriendsOK,skip.1],Or.inl skip⟩
  · exact ⟨h.friends dec init,.inr ⟨_,_,_,_,h,h.failed dec init⟩⟩

end Joint.ModuleSupport.Delta
