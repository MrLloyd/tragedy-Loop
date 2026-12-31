import Protagonist.ModuleJsonProof

/-! 只刻画第四层生成的文字片段。层数按最深容器计，数组的长度和数字、字符串的长度均不设限。 -/
namespace Joint.Fourth
open Lean Rule SlotRelation CastStage CastWire
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace Wire
inductive Fragment : Nat → Json → Prop
  | empty {n} : Fragment n .null
  | word {n} (s : String) : Fragment n (.str s)
  | number {n} (m : Nat) : Fragment n (.num (JsonNumber.fromNat m))
  | list {n} {xs : List Json} (each : ∀ x ∈ xs, Fragment n x) :
      Fragment (n+1) (.arr xs.toArray)
  | object {n} {xs : List (String × Json)} (unique : (xs.map Prod.fst).Nodup)
      (each : ∀ x ∈ xs, Fragment n x.2) : Fragment (n+1) (Json.mkObj xs)

namespace Fragment

theorem optionStr {n} (v : Option String) : Fragment n (toJson v) := by
  cases v with
  | none => exact empty
  | some s => exact word s

theorem optionNat {n} (v : Option Nat) : Fragment n (toJson v) := by
  cases v with
  | none => exact empty
  | some s => exact number s

theorem mapped {α : Type} {n} (xs : List α) (f : α → Json)
    (each : ∀ a, Fragment n (f a)) : Fragment (n+1) (.arr (xs.map f).toArray) := by
  apply list
  intro x mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact each _

theorem day (entry : Entry) : Fragment 3 (asJson entry) := by
  obtain ⟨num,title,note,event,actor⟩ := entry
  unfold asJson
  apply object (by simp only [List.map_cons,List.map_nil];decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact number _
  all_goals exact word _

theorem face (v : Option Slot) : Fragment 2 ((v.map faceJson).getD .null) := by
  cases v with
  | none => exact empty
  | some v =>
    change Fragment 2 (faceJson v)
    unfold faceJson
    apply object (by simp only [List.map_cons,List.map_nil];decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact word _
    · exact optionStr _

theorem card (g : Input) (d : Digits) (k : String) : Fragment 3 (cardJson g d k) := by
  rw [sent_card]
  unfold encodedCard
  apply object (by simp only [List.map_cons,List.map_nil];decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl)
  · exact word _
  · exact face _
  · exact optionStr _
  · apply mapped
    rintro ⟨a,b⟩
    change Fragment 1 (.arr [Json.str a,toJson b].toArray)
    apply list
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact word _
    · exact number _

theorem extras {b g cap i d} (dec : Decoded b g cap i d) : Fragment 4 d.ex := by
  obtain ⟨n,c,t,z,a,y,eq⟩ := parameters dec
  rw [eq]
  unfold supplied
  apply object (by simp only [List.map_cons,List.map_nil];decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals first | exact optionNat _ | exact optionStr _

theorem generated {b g cap i d} (dec : Decoded b g cap i d) :
    Fragment 5 (d.json b g) := by
  have xs : Fragment 4 (toJson g.p.x) := by
    rw [array_json]
    exact mapped _ _ (fun x => word x)
  have calendar : Fragment 4 (toJson (Make.calendarJson d.ds d.dates)) := by
    rw [days,jsons]
    exact mapped _ _ day
  have roster : Fragment 4 (toJson (d.ns.map (Make.cardJson g.roster.board (d.roles g)))) := by
    rw [jsons]
    exact mapped _ _ (card g d)
  have extra := extras dec
  simp only [Digits.json]
  cases b.d <;> simp only [Option.toList_none,Option.toList_some,List.map_nil,List.map_cons,
    List.cons_append,List.nil_append] <;>
    apply object (by simp only [List.map_cons,List.map_nil];decide)
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false]
  · rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | exact word _ | exact number _ | exact xs | exact calendar | exact roster | exact extra
  · rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | exact word _ | exact number _ | exact xs | exact calendar | exact roster | exact extra

end Fragment
end Wire

theorem OnPage.fragment {j : Json} {page : Recheck} (origin : OnPage page j) :
    Wire.Fragment 5 j := by
  obtain ⟨p,k,d,_,dec,rfl⟩ := located_address (o:=page.origin)
    (cap:=(axis page).cap) (i:=(axis page).page) origin
  exact Wire.Fragment.generated dec

end Joint.Fourth
