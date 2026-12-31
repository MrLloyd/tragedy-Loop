import Protagonist.ModuleJsonDecode
import Protagonist.ModuleJsonFields
import Protagonist.ModuleJsonFragment
import Protagonist.FourthModule

/-! 生成页、原位和实际重读的连接。重插序只在证明中出现。
    实际入口若漏掉有真原史的生成票，必能给出失配的具体键。 -/
namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {j u : Json} {page : Recheck} {s : Session} {pos : StepReuse.Address}
  {ls : List Label} {root : State}

theorem Wire.same {b : Seed} {g : Input} {d : Digits} {cap i : Nat}
    (dec : Decoded b g cap i d) :
    Casting.decode (d.json b g) = Casting.decode (ordered (d.json b g)) :=
  (successful dec false).trans (successful dec true).symm

theorem OnPage.encoded (origin : OnPage page j) :
    ∃ r, Casting.decode j = .ok r ∧ Casting.decode (Wire.ordered j) = .ok r := by
  obtain ⟨p,k,d,_,dec,rfl⟩ := located_address (o:=page.origin)
    (cap:=(axis page).cap) (i:=(axis page).page) origin
  exact ⟨CastWire.expected _ _ _,Wire.successful dec false,Wire.successful dec true⟩

theorem OnPage.readback (origin : OnPage page j) :
    Casting.decode j = Casting.decode (Wire.ordered j) := by
  obtain ⟨_,first,last⟩ := origin.encoded
  exact first.trans last.symm

theorem Ready.ordered_page (h : Ready s) (next : Next s page pos)
    (hf : page.turn % 3 ≠ 2) (origin : OnPage page j)
    (parsed : Json.parse j.compress = .ok (Wire.ordered j))
    (history : OriginalHistory s.plan.q j.compress ls) :
    ∃ r, Delivered s (ticketAt s.plan.q page j pos) (Wire.ordered j) r :=
  h.generated_page next hf origin parsed origin.readback history

/-- 只用本次原史成功读出的行。若实参全同，则保留原始 root 和重放，不另取证人。 -/
theorem Ready.fields_page {x y : Row} {t : State}
    (h : Ready s) (next : Next s page pos) (hf : page.turn % 3 ≠ 2)
    (origin : OnPage page j) (parsed : Json.parse j.compress = .ok u)
    (init : Start s.plan.q u root) (run : replay Round.program root ls = .ok t)
    (hit : exactView s.plan.q.target t = true)
    (left : Casting.decode j = .ok x) (right : Casting.decode u = .ok y)
    (same : ∀ k ∈ Wire.keys, x.lookup k = y.lookup k) :
    Delivered s (ticketAt s.plan.q page j pos) u root := by
  have read := (Wire.read_iff left right).mpr same
  have first := (start_transfer h.issued read).mpr init
  have chosen := (all_origin h.issued next.at_slot.1 first run hit
    (cap:=(axis page).cap) (i:=(axis page).page)).mpr origin
  exact h.execute (next.at_slot.2.trans (send hf chosen)) parsed init

/-- 无额外解析或行相等假设。所有失配均由实串上的成功原史和两个成功解码给出。 -/
theorem Ready.actual_page (h : Ready s) (next : Next s page pos)
    (hf : page.turn % 3 ≠ 2) (origin : OnPage page j)
    (history : OriginalHistory s.plan.q j.compress ls) :
    ∃ u root t x y, Json.parse j.compress = .ok u ∧ Start s.plan.q u root ∧
      replay Round.program root ls = .ok t ∧ exactView s.plan.q.target t = true ∧
      Casting.decode j = .ok x ∧ Casting.decode (Wire.ordered j) = .ok x ∧
      Casting.decode u = .ok y ∧ Casting.validate y = .ok () ∧
      (Delivered s (ticketAt s.plan.q page j pos) u root ∨
       (u ≠ Wire.ordered j ∧ ∃ k ∈ Wire.keys, x.lookup k ≠ y.lookup k)) := by
  obtain ⟨u,root,t,parsed,init,run,hit⟩ := history
  obtain ⟨x,left,ordered⟩ := origin.encoded
  have began := init.1
  unfold Flow.beginGame at began
  obtain ⟨y,accepted,_⟩ := SlotBridge.bindOK.mp began
  obtain ⟨right,valid⟩ := (Casting.parse_iff _ _).mp accepted
  refine ⟨u,root,t,x,y,parsed,init,run,hit,left,ordered,right,valid,?_⟩
  by_cases same : ∀ k ∈ Wire.keys, x.lookup k = y.lookup k
  · exact .inl (h.fields_page next hf origin parsed init run hit left right same)
  refine .inr ⟨fun eq => same ((Wire.read_iff left right).mp
    (origin.readback.trans (congrArg Casting.decode eq.symm))),?_⟩
  obtain ⟨k,neq⟩ := Classical.not_forall.mp same
  exact ⟨k,Classical.not_imp.mp neq⟩

/-- 缺失当前票即产生标准库受限片段的反例，并定位到两行中不一致的键。 -/
theorem Ready.missed_page (h : Ready s) (next : Next s page pos)
    (hf : page.turn % 3 ≠ 2) (origin : OnPage page j)
    (history : OriginalHistory s.plan.q j.compress ls)
    (missed : s.pick ≠ .ticket (ticketAt s.plan.q page j pos)) :
    Wire.Fragment 5 j ∧ Json.parse j.compress ≠ .ok (Wire.ordered j) ∧
      ∃ u x y, Json.parse j.compress = .ok u ∧ Casting.decode j = .ok x ∧
        Casting.decode u = .ok y ∧ ∃ k ∈ Wire.keys, x.lookup k ≠ y.lookup k := by
  obtain ⟨u,_,_,x,y,parsed,_,_,_,left,_,right,_,sent|⟨diff,key⟩⟩ :=
    h.actual_page next hf origin history
  · exact False.elim (missed sent.1)
  exact ⟨origin.fragment,fun bad => diff (Except.ok.inj (parsed.symm.trans bad)),
    u,x,y,parsed,left,right,key⟩

/-- 已经取到的任何票都直接读正式原串，原文格与优先队列也适用。 -/
theorem Ready.picked_history (h : Ready s) {k : Ticket} (picked : s.pick = .ticket k)
    (history : OriginalHistory s.plan.q k.w ls) :
    ∃ u root, Json.parse k.w = .ok u ∧ Start s.plan.q u root ∧ Delivered s k u root ∧
      ∃ z, AtStop s.plan.q k.w u (generated s k root) z ls := by
  obtain ⟨u,root,_,parsed,init,run,hit⟩ := history
  have sent := h.execute picked parsed init
  obtain ⟨_,_,_,stops⟩ := sent.2
  exact ⟨u,root,parsed,init,sent,(stops ls).mp ⟨_,_,_,parsed,init,run,hit⟩⟩

end Joint.Fourth
