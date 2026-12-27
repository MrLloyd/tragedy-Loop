import Inverse.Cutoff
import Inverse.OpeningDomain

/-! 恢复首轮成功路径。先从正式选择域恢复每条原始标签。 -/
namespace Inverse.RecoverPath
open Rule Rule.Machine Rule.Space.Cost Rule.Control

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def heroes := ["0","1","2"]
def lead (i : String) : Label := ⟨.pick heroes,[.key "席" i]⟩
def area (z : String) : Label := ⟨.pick ["J"],[.key "区域" z]⟩
def draw (x : String) : Label := ⟨.draw,[.key "文本" x]⟩
def vote (x : Bool) : Label := ⟨.pick heroes,[.b x]⟩

theorem offered {s t : State} {k : String} {l : Label} (pc : s.pc = pcAt k)
    (edge : step Round.program s l = .ok t) :
    ∃ n : Normal, n.node ∈ Round.program.nodes ∧ n.node.key = k ∧ n.tail = [] ∧
      l ∈ n.labels ∧ execute Round.program s n l = .ok t ∧
      ∃ snap, bindOffer Round.program.library snap [] n.node.offer = .ok (n.mode,n.dom,n.binding) := by
  obtain ⟨n,norm,legal,run⟩ := edge_iff.mp edge
  obtain ⟨f,hf,mem,key,_,offer⟩ := normalized_offer norm
  rw [pc] at hf
  have fe := Work.run.inj (Cursor.live.inj hf).1
  subst f
  exact ⟨n,mem,key,(Cursor.live.inj hf).2.symm,legal,run,_,offer⟩

theorem listed {n : Normal} {l : Label} {m : Mode} {rows : List (List V)} {b : Bindings}
    {a : Result (Mode × Space.Domain V × Bindings)}
    (legal : l ∈ n.labels) (h : a = .ok (n.mode,n.dom,n.binding))
    (ok : a = .ok (m,.rows rows,b)) :
    l ∈ rows.map (Label.mk m) ∧ n.binding = b := by
  obtain ⟨mode,h'⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans ok))
  obtain ⟨dom,bind⟩ := Prod.mk.inj h'
  exact ⟨by simpa [Normal.labels,mode,dom,Space.Domain.enumerate] using legal,bind⟩

private def offers (k : String) := (Round.program.nodes.filter (·.key == k)).map Node.offer

private theorem member {n : Node} {k : String} (hn : n ∈ Round.program.nodes) (hk : n.key = k) :
    n.offer ∈ offers k := List.mem_map.mpr ⟨n,List.mem_filter.mpr ⟨hn,by simp [hk]⟩,rfl⟩

theorem leader_label {s t : State} {l : Label} (pc : s.pc = pcAt "首队长")
    (edge : step Round.program s l = .ok t) : ∃ i ∈ heroes, l = lead i := by
  obtain ⟨n,hn,hk,_,hl,_,snap,offer⟩ := offered pc edge
  have choice := member hn hk
  have catalog : offers "首队长" = [.select History.people History.people] := rfl
  rw [catalog,List.mem_singleton] at choice
  rw [choice] at offer
  have ok : bindOffer Round.program.library snap [] (.select History.people History.people) =
      .ok (.pick heroes, .rows (heroes.map fun i => [V.key "席" i]), .one) := by
    simp only [bindOffer,History.people,Casting.klist,eval.eq_1]
    rfl
  have got := (listed hl offer ok).1
  rw [List.map_map,List.mem_map] at got
  obtain ⟨i,hi,he⟩ := got
  exact ⟨i,hi,he.symm⟩

theorem area_label {s t : State} {l : Label} (pc : s.pc = pcAt "手下初区")
    (edge : step Round.program s l = .ok t) : ∃ z ∈ Opening.boards, l = area z := by
  obtain ⟨n,hn,hk,_,hl,_,snap,offer⟩ := offered pc edge
  have choice := member hn hk
  have catalog : offers "手下初区" = [.select History.author Deal.boards] := rfl
  rw [catalog,List.mem_singleton] at choice
  rw [choice] at offer
  have ok : bindOffer Round.program.library snap [] (.select History.author Deal.boards) =
      .ok (.pick ["J"], .rows (Opening.boards.map fun z => [V.key "区域" z]), .one) := by
    simp only [bindOffer,History.author,Casting.klist,Deal.boards,eval.eq_1]
    rfl
  have got := (listed hl offer ok).1
  rw [List.map_map,List.mem_map] at got
  obtain ⟨z,hz,he⟩ := got
  exact ⟨z,hz,he.symm⟩

open Casting Deal in
private theorem letters (s : Snapshot) :
    eval Round.program.library s [] (expr "LL.双射") =
      .ok (.many .seq Casting.textT (Finale.orders.map fun kv => V.key "文本" kv.1)) := by
  let rest := ((locate "LL.双射" Round.program.library).map Prod.snd).getD []
  have found : locate "LL.双射" Round.program.library =
      some (pureDef "LL.双射" Finale.lettersT Finale.drawDomain,rest) := by rfl
  rw [expr,eval.eq_9,found,E.b,eval.eq_1]
  change eval rest s [("_单位",.b true)] Finale.drawDomain = _
  simp only [Finale.drawDomain,fieldsOf,collect,flat,Finale.orderRows,Finale.orders,
    List.map_cons,List.map_nil,eval.eq_8,E.empty,eval.eq_1,Bind.bind,Except.bind,
    List.foldlM_cons,List.foldlM_nil,acc,v,E.cat,E.one,E.first,eval.eq_2,eval.eq_4,
    eval.eq_5,List.lookup_cons,need,Unary.apply,Binary.apply,Pure.pure,Except.pure,
    beq_self_eq_true,V.pack,arrange]
  rfl

theorem draw_label {s t : State} {l : Label} (pc : s.pc = pcAt "字母")
    (edge : step Round.program s l = .ok t) :
    ∃ pair ∈ Finale.orders, l = draw pair.1 := by
  obtain ⟨n,hn,hk,_,hl,_,snap,offer⟩ := offered pc edge
  have choice := member hn hk
  have catalog : offers "字母" = [.draw (Casting.expr "LL.双射")] := rfl
  rw [catalog,List.mem_singleton] at choice
  rw [choice] at offer
  have ok : bindOffer Round.program.library snap [] (.draw (Casting.expr "LL.双射")) =
      .ok (.draw,.rows (Finale.orders.map fun pair => [V.key "文本" pair.1]),.one) := by
    simp only [bindOffer,letters,Bind.bind,Except.bind,List.map_map]
    rfl
  have got := (listed hl offer ok).1
  rw [List.map_map,List.mem_map] at got
  obtain ⟨x,hx,he⟩ := got
  exact ⟨x,hx,he.symm⟩

end Inverse.RecoverPath
