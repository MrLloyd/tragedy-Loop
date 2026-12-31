import Protagonist.Fourth

/-! 将同一制作的完整语义槽与原始写法对齐。槽来源的次序或省写只改变出处，
    调用 F2.复制、F2.f₀ 和重装时仍读取原卡的同一对表里。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

structure Cast (s : Seed) (g : Input) (d : Digits) : Prop where
  pos : ∃ c k, Decoded s g c k d
  legal : Casting.Valid (CastWire.expected s g d)
  hidden : "临时工？" ∉ g.names

theorem cast (dec : Decoded s g cap i d) (init : Start q (d.json s g) root) : Cast s g d := by
  refine ⟨⟨_,_,dec⟩,parsed_ok dec init,?_⟩
  intro m
  apply (Ledger.reachable_roster init.1 .initial).hidden
  rw [Invariant.names,Invariant.items,configured dec init .initial (k := "roster") (by decide)]
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (f := card g (d.given g))
    ((CastWire.reordered dec).symm.subset m),rfl⟩

def originalName (d : Digits) (a : String) :=
  if a == "模仿犯" then (parameter d.ex "copy").getD a else a

def base (g : Input) (d : Digits) (a : String) :=
  ((whole g d).lookup (originalName d a)).getD ModuleSupport.civilian

def host (a : String) := if a == "临时工？" then "临时工" else a

def slot (g : Input) (d : Digits) (a : String) := base g d (host a)

def pair (x : Slot) : V :=
  .pair (.key "身份" x.front) ((x.back.map (V.just ∘ V.key "身份")).getD (.null roleT))

theorem Cast.copy (h : Cast s g d) (m : "模仿犯" ∈ g.names) :
    ∃ b ∈ d.ns, parameter d.ex "copy" = some b ∧ b ≠ "模仿犯" := by
  obtain ⟨_,_,dec⟩ := h.pos
  have present := (decoded_extras dec).1
  rw [Copies,if_pos (List.contains_iff_mem.mpr m)] at present
  obtain ⟨b,mem,eq⟩ := List.mem_map.mp present
  have nd := (CastWire.reordered dec).nodup (CastWire.distinct_names h.legal)
  exact ⟨b,(CastWire.reordered dec).symm.subset (List.mem_of_mem_erase mem),
    eq.symm,fun bad => nd.not_mem_erase (bad ▸ mem)⟩

theorem Cast.assigned (h : Cast s g d) (m : a ∈ g.names) :
    ∃ r, (whole g d).lookup (originalName d a) = some r := by
  obtain ⟨_,_,dec⟩ := h.pos
  have valid : originalName d a ∈ g.names ∧ originalName d a ≠ "模仿犯" := by
    by_cases name : a = "模仿犯"
    · subst a
      obtain ⟨b,mem,eq,ne⟩ := h.copy m
      simpa [originalName,eq] using And.intro ((CastWire.reordered dec).subset mem) ne
    · simpa [originalName,name] using And.intro m name
  have mem : originalName d a ∈ (whole g d).map Prod.fst := by
    rw [whole,List.map_append,List.mem_append,(named_projections dec).1]
    by_cases out : originalName d a = "局外人"
    · left
      have alt := dec.2.2.2.1
      rw [CastStage.outside,if_pos (List.contains_iff_mem.mpr (out ▸ valid.1))] at alt
      obtain ⟨k,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? alt)
      simp [← eq,out]
    · exact .inr (g.order.symm.subset (List.mem_filter.mpr
        ⟨valid.1,by simp [Make.ordinary,out,valid.2]⟩))
  obtain ⟨⟨key,r⟩,present,eq⟩ := List.mem_map.mp mem
  change key = _ at eq
  subst key
  exact ⟨r,SlotBridge.lookup_mem (whole_nodup dec h.legal) present⟩

theorem Cast.read (h : Cast s g d) (mem : host a ∈ g.names) :
    (exactScope s g d).read a "0" = some (slot g d a) := by
  obtain ⟨r,eq⟩ := h.assigned mem
  have same : (exactScope s g d).origin a = originalName d (host a) := rfl
  rw [Scope.read,Scope.options,same]
  change (do let k ← "0".toNat?; (match (whole g d).lookup (originalName d (host a)) with
      | some x => [x] | none => pool g (originalName d (host a)))[k]?) = _
  rw [slot,base,eq,show "0".toNat? = some 0 from decimal_index 0]
  rfl

theorem Cast.wire (h : Cast s g d) (mem : a ∈ g.names) :
    ∃ r, (d.given g).lookup (originalName d a) = some r ∧
      r.front = (base g d a).front ∧ r.back = (base g d a).back := by
  obtain ⟨_,_,dec⟩ := h.pos
  obtain ⟨r,find⟩ := h.assigned mem
  have seen : (originalName d a,r) ∈ assignment g d := by
    obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp find
    change _ ∈ whole g d
    rw [eq]
    simp
  obtain ⟨⟨n,b⟩,m,same⟩ := List.mem_map.mp ((actual_roles dec).symm.subset
    (List.mem_map_of_mem (f := CastStage.faceOf) seen))
  simp only [CastStage.faceOf,facesOnly,Prod.mk.injEq] at same
  obtain ⟨rfl,front,back⟩ := same
  exact ⟨b,SlotBridge.lookup_mem (CastWire.given_distinct dec h.legal) m,
    by simpa [base,find] using front,by simpa [base,find] using back⟩

end Joint.ModuleSupport.Real
