import Protagonist.ModuleEndButterfly
import Protagonist.ModulePlacedRoles

/-! 正式来源的顺序只改变书写。非空来源可以省写的充分前提是同面
    所有槽的来源一致，因而不能将别的规则来源透传为 AHR.R3。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace ConditionCard
open Rule.Space
variable {x y w : Slot} {stock : List Slot} {code : Nat}

def Written (stock : List Slot) (x y : Slot) :=
  facesOnly y = facesOnly x ∧
    (y.sources.Perm x.sources ∨
      (y.sources = [] ∧ ∀ z ∈ stock, facesOnly z = facesOnly x → z.sources = x.sources))

theorem perm
    (get : ((Family.permutations x.sources).map (fun rows => {x with sources := rows})).get code = some y) :
    Written stock x y := by
  obtain ⟨ys,m,rfl⟩ := Option.map_eq_some'.mp get
  change Rule.Space.injectionAt x.sources.length x.sources code = some ys at m
  rw [Rule.Space.injectionAt_eq] at m
  exact ⟨rfl,.inl ((Family.injections_perm _ _ _ rfl).mp (List.mem_of_getElem? m))⟩

theorem writing (got : (Make.writing stock x).get code = some y) : Written stock x y := by
  simp only [Make.writing] at got
  split at got
  · rename_i may
    simp only [Family.interleave,Family.weave,Family.ofList,Family.map] at got
    split at got
    · contradiction
    simp only [Bind.bind,Option.bind_eq_some] at got
    obtain ⟨f,idx,res⟩ := got
    have mem := List.mem_of_getElem? idx
    split at res
    · rcases List.mem_cons.mp mem with rfl|tail
      · exact perm res
      · rw [List.mem_singleton.mp tail] at res
        have e := List.mem_singleton.mp (List.mem_of_getElem? res)
        subst y
        refine ⟨rfl,.inr ⟨rfl,?_⟩⟩
        intro z m same
        have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp may).2 _ m
        obtain ⟨front,back⟩ := Prod.mk.inj same
        simpa only [front,back,bne_self_eq_false,Bool.false_or,beq_iff_eq] using ok
    · contradiction
  · exact perm got

theorem paired {ns : List String} {xs ys : List Slot}
    (hit : (Make.labels stock xs).get code = some ys)
    (mem : (a,x) ∈ ns.zip xs) : ∃ y, (a,y) ∈ ns.zip ys ∧ Written stock x y := by
  induction xs generalizing ns code ys with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨z,tail,rfl,one,more⟩ := split_source hit
    cases ns with
    | nil => contradiction
    | cons n ns =>
      rcases List.mem_cons.mp mem with eq|later
      · cases eq; exact ⟨_,List.mem_cons_self,writing one⟩
      · obtain ⟨k,here,ok⟩ := ih more later
        exact ⟨_,List.mem_cons_of_mem _ here,ok⟩

theorem ordinary (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (mem : a ∈ g.names) (ok : Make.ordinary a) :
    ∃ w, (d.given g).lookup a = some w ∧ Written g.stock (slot g d a) w ∧ slot g d a ∈ g.stock := by
  obtain ⟨out,copy⟩ := Bool.and_eq_true_iff.mp ok
  have real : a ≠ "临时工？" := fun eq => (cast dec init).hidden (eq ▸ mem)
  obtain ⟨x,look⟩ := (cast dec init).assigned mem
  have named : originalName d a = a := by simp [originalName,bne_iff_ne.mp copy]
  rw [named] at look
  have same : slot g d a = x := by simp [slot,base,Real.host,real,named,look]
  rw [same]
  have seen : (a,x) ∈ whole g d := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp look
    rw [eq];simp
  have valid := (List.mem_append.mp seen).resolve_left (by
    intro alt
    have entry := List.mem_of_getElem? dec.2.2.2.1
    unfold CastStage.outside at entry
    split at entry
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp entry
      rw [←eq] at alt
      exact bne_iff_ne.mp out (Prod.mk.inj (List.mem_singleton.mp alt)).1
    · rw [List.mem_singleton.mp entry] at alt;contradiction)
  obtain ⟨y,given,write⟩ := paired dec.2.2.1 valid
  have body : (a,y) ∈ d.given g := List.mem_append_left _ given
  refine ⟨y,SlotBridge.lookup_mem (CastWire.given_distinct dec (cast dec init).legal) body,write,?_⟩
  apply ((g.exact_iff _).mp dec.1).1.subset
  have image : x ∈ (CastStage.named g.sorted d.sem).map Prod.snd :=
    List.mem_map.mpr ⟨_,valid,rfl⟩
  rw [(named_projections dec).2] at image
  exact image

end ConditionCard

end Joint.ModuleSupport.Delta
