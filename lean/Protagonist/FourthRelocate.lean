import Protagonist.FourthReindex

namespace Joint.Fourth.Arrange
open Lean Rule CastStage SlotRelation
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
  {xs ys stock spells : List Slot} {as bs : List String}

/-! 同一制作文字在有许可与全许可的原生成族之间搬运。此引理不对真实 H/F
    重新排序，不向求解器引入新地址。原 H/F 上的排除另由逐位选择定理处理。 -/

variable {allow : AllowSlot}

def Permits (allow : AllowSlot) (g : Input) (d : Digits) :=
  ∀ a y, (a,y) ∈ (g.sorted.map Prod.fst).zip d.sem →
    allow g.p.y g.p.x a y.front y.back = true

theorem relocate (dec : Decoded s g cap i d) (ok : Permits allow g d) :
    (Make.branch s g.roster g.p cap allow).describes (d.json s g) := by
  let b : Input := {g with allowed := allow}
  have order : (g.sorted.map Prod.fst).Perm (b.sorted.map Prod.fst) :=
    g.order.trans b.order.symm
  have sizes := (g.length_ok dec.1).1
  have spell : (Make.labels g.stock d.sem).describes d.raw := in_seq dec.2.2.1
  obtain ⟨xs,ws,perm,pair,labels,same⟩ := move_writing order (sizes.trans g.order.length_eq.symm) spell
  have moved : b.exactTest xs = true := by
    have within : xs.Perm b.stock := perm.trans (((g.exact_iff _).mp dec.1).1)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true within,
      permit (perm.length_eq.trans (sizes.trans b.order.length_eq.symm))
        (fun a x m => ok a x (pair.mem_iff.mp m))⟩
  let swapped := {d with sem := xs, raw := ws}
  have roles (k : String) : (swapped.roles b).lookup k = (d.roles g).lookup k := by
    unfold raw at same
    simp only [Digits.roles,List.lookup_append,swapped,same]
    rfl
  have cards : d.ns.map (Make.cardJson b.roster.board (swapped.roles b)) =
      d.ns.map (Make.cardJson g.roster.board (d.roles g)) := by
    apply List.map_congr_left
    intro k _
    simp only [Make.cardJson,roles]
    rfl
  have identical : swapped.json s b = d.json s g := by
    unfold Digits.json
    rw [show swapped.ns = d.ns from rfl,cards]
  rw [←identical]
  exact from_digits (s:=s) (g:=b) (d:=swapped) moved (in_axes (g:=g) (d:=d) dec) labels
    (in_product dec.2.2.2.2.2.2)

theorem change_domain {old : AllowSlot} {ps : List Structure} {j : Json}
    (addr : (assemble s ps cap old).get i = some j)
    (all : ∀ (b : Input) (_ : b.roster ∈ Make.delayed s) (_ : b.p ∈ ps)
      (_ : b.allowed = old) k d, Decoded s b cap k d → d.json s b = j → Permits allow b d) :
    ∃ k, (assemble s ps cap allow).get k = some j := by
  unfold assemble Family.interleave at addr
  obtain ⟨f,idx,value,_,_⟩ := weave_at addr
  obtain ⟨r,hr,inList⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_of_getElem? idx)).1
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inList
  let b : Input := ⟨r,p,old⟩
  obtain ⟨d,dec,rfl⟩ := decode_address (g:=b) value
  have moved := relocate dec (all b hr hp rfl _ d dec rfl)
  have seen := (assemble_exact s ps cap allow true (d.json s b)).mpr ⟨r,hr,p,hp,moved⟩
  obtain ⟨k,_,hit⟩ := ((assemble s ps cap allow).exact _).mp seen
  exact ⟨k,hit⟩

end Joint.Fourth.Arrange
