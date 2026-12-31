import Protagonist.Fourth

/-! 在实际领票处共同检查初见、槽占用和各次读面。原始文字和优先队列
    无须经过生成页上的同值搬运。恢复票也使用当前版许可和目标。 -/
namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources ModuleSupport.Delta
set_option maxRecDepth 22000
set_option maxHeartbeats 1450000

variable {s : Session} {q : Query} {j u : Json} {root t : State} {ls : List Label}
    {o : Origin} {cap i : Nat} {page : Recheck} {pos : StepReuse.Address}

theorem fs_origin (h : Issued s) (whereAt : Revisit s o)
    (fs : s.plan.q.header.m = "FS") (init : Start s.plan.q j root)
    (run : replay Round.program root ls = .ok t) (hit : exactView s.plan.q.target t = true) :
    selectCandidate s.plan.q o cap i = some (some j) ↔
      (o.plan.family (atCap o cap)).get i = some j := by
  obtain ⟨v,vs,cols,seat⟩ := h.first
  refine ⟨select_sound,fun got => ?_⟩
  obtain ⟨p,k,d,_,dec,rfl⟩ := located_address got
  exact selection init (Receipt.necessary init run hit) ⟨got,fs_given (whereAt.built h) cols seat fs init
    (intact_origin dec init) run hit⟩

/-- 同一位置在发票之前的两次下标解码。 -/
def axis (page : Recheck) : Address :=
  if page.turn % 3 == 0 then ⟨0,page.turn / 3⟩ else diagonal (page.turn / 3)

def OnPage (page : Recheck) (j : Json) :=
  (page.origin.plan.family (atCap page.origin (axis page).cap)).get (axis page).page = some j

def ticketAt (q : Query) (page : Recheck) (j : Json) (pos : StepReuse.Address) : Ticket :=
  ⟨j.compress,true,q.budget (axis page).cap,pos⟩

theorem send (hf : page.turn % 3 ≠ 2)
    (chosen : selectCandidate q page.origin (axis page).cap (axis page).page = some (some j)) :
    pickSlot q page pos = .ticket (ticketAt q page j pos) := by
  unfold pickSlot
  dsimp only
  rw [if_neg (by simpa using hf)]
  unfold ticketAt
  unfold axis at *
  split <;> rename_i branch <;> simp [candidate,branch] at chosen ⊢ <;> simp [chosen]

theorem raw_page (raw : page.turn % 3 = 2) :
    let a := diagonal (page.turn / 3)
    let b := diagonal a.cap
    pickSlot q page pos = .ticket ⟨writing b.cap a.page,false,b.page,pos⟩ := by
  simp [pickSlot,raw]

/-- 不管是否有旧命中，精确给出本次出队的位置。 -/
def Next (s : Session) (page : Recheck) (pos : StepReuse.Address) :=
  s.prior = [] ∧
  ((∃ tail, s.recovery = page :: tail ∧ pos = recheckAddress page s.table.consumed) ∨
    s.recovery = [] ∧ page = ⟨s.origin,s.turn⟩ ∧ pos = originalAddress s.turn)

theorem Next.at_slot (next : Next s page pos) :
    Revisit s page.origin ∧ s.pick = pickSlot s.plan.q page pos := by
  rcases next with ⟨old,⟨tail,list,rfl⟩|⟨list,rfl,rfl⟩⟩
  · exact ⟨.inr (.inl ⟨page,by rw [list];simp,rfl⟩),by rw [pick,old,list]⟩
  · exact ⟨.inl rfl,by rw [pick,old,list]⟩

theorem next_slot (old : s.prior = []) : ∃ page pos, Next s page pos := by
  cases cur : s.recovery with
  | nil => exact ⟨_,_,old,.inr ⟨cur,rfl,rfl⟩⟩
  | cons page tail => exact ⟨_,_,old,.inl ⟨_,cur,rfl⟩⟩

theorem fs_ticket (h : Issued s) (next : Next s page pos) (hf : page.turn % 3 ≠ 2)
    (origin : OnPage page j) (fs : s.plan.q.header.m = "FS")
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView s.plan.q.target t = true) :
    s.pick = .ticket (ticketAt s.plan.q page j pos) :=
  next.at_slot.2.trans (send hf ((fs_origin h next.at_slot.1 fs init run hit).mpr origin))

theorem fs_entry {lines} (session : EntryCoverage.feed none lines = some s)
    (next : Next s page pos) (hf : page.turn % 3 ≠ 2)
    (origin : OnPage page j) (fs : s.plan.q.header.m = "FS")
    (parsed : Json.parse j.compress = .ok u) (read : Casting.decode j = Casting.decode u)
    (history : OriginalHistory s.plan.q j.compress ls) :
    let k := ticketAt s.plan.q page j pos
    s.pick = .ticket k ∧
    ∃ root tab, s.one = .ok (s.accept (finish s.plan.q k.w u (generated s k root)) tab) ∧
      tab.decks = saveDeck s.table.decks k.w (generated s k root) ∧
      (∀ r, OriginalHistory s.plan.q k.w r ↔
        ∃ t, AtStop s.plan.q k.w u (generated s k root) t r) := by
  have h := EntrySources.actual session
  obtain ⟨r,t,init,run,hit⟩ := (original_wire h parsed read).mp history
  have chosen := fs_ticket h next hf origin fs init run hit
  exact ⟨chosen,r,EntrySources.one session chosen parsed ((start_transfer h read).mp init)⟩

end Joint.Fourth
