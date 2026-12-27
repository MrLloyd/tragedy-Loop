import Rules.PositionDead
import Rules.PositionTravel
import Rules.RosterPlacement
import Rules.RosterRoles

namespace Rule.Position
open Machine Space.Cost Space.Safety Ledger Invariant
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def Valid (es xs : List V) := (xs.map key).Nodup ∧ (xs.map key) ⊆ es ∧ good xs

theorem identical {xs : List V} (h : (xs.map key).Nodup) {x y}
    (one : x ∈ xs) (two : y ∈ xs) (eq : key x = key y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp one with rfl|left <;> rcases List.mem_cons.mp two with rfl|right
    · rfl
    · exact False.elim (h.1 (eq.symm ▸ List.mem_map_of_mem right))
    · exact False.elim (h.1 (eq ▸ List.mem_map_of_mem left))
    · exact ih h.2 left right

theorem from_initial {s t} (h : InitialLocation.result s t) :
    Valid (entities s.now) (items t.now "loc") := by
  refine ⟨h.1,fun a m => (h.2 a m).1,?_⟩
  intro x m
  obtain ⟨z,whereAt,read⟩ := (h.2 (key x) (List.mem_map_of_mem m)).2
  exact ⟨_,_,identical h.1 m read rfl,z,whereAt,rfl⟩

theorem Valid.add {es xs a z} (h : Valid es xs)
    (mem : V.key "卡" a ∈ es) (new : V.key "卡" a ∉ xs.map key)
    (area : z ∈ Deal.boardNames) : Valid es (site a z::xs) := by
  refine ⟨List.nodup_cons.mpr ⟨new,h.1⟩,?_,?_⟩
  · intro i m
    rcases List.mem_cons.mp m with rfl|tail
    · exact mem
    · exact h.2.1 tail
  · intro i m
    rcases List.mem_cons.mp m with rfl|tail
    · exact ⟨_,_,rfl,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ area),rfl⟩
    · exact h.2.2 _ tail

theorem Valid.student {r xs ds}
    (prev : Valid (entities r) xs)
    (h : extra "转校生" "学校" (xs.map key) ds (V.key "卡" "转校生" ∈ names r)) :
    Valid (entities r) (ds ++ xs) := by
  rcases h with rfl|⟨rfl,new,present⟩
  · exact prev
  · exact prev.add (by unfold entities; split <;> simp [present]) new (by decide)

theorem Valid.temp {r xs ts}
    (prev : Valid (entities r) xs) (dead : items r "dead" ⊆ xs.map key)
    (h : extra "临时工？" "都市" (xs.map key) ts (V.key "卡" "临时工" ∈ items r "dead")) :
    Valid (entities r) (ts ++ xs) := by
  rcases h with rfl|⟨rfl,new,was⟩
  · exact prev
  · have listed := prev.2.1 (dead was)
    have present : V.key "卡" "临时工？" ∈ entities r := by
      unfold entities at listed ⊢
      split <;> simp_all
    exact prev.add present new (by decide)

theorem valid_table {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Valid (entities s.now) (items s.now "loc") := by
  induction reach with
  | initial =>
    have empty : first.now.lookup "loc" = some (.many .seq Deal.locT []) :=
      Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    simp [Valid,items,empty,good]
  | @extend s t l reach edge ih =>
    have fixed := Invariant.write_locked (p:=Round.program)
      (Invariant.no_config_write _ _ "roster" (by decide)) edge
    have same : entities t.now = entities s.now := by simp only [entities,names,items,fixed]
    rw [same]
    cases changes init reach edge with
    | reset src data => exact from_initial (reset_position (t:=t) init reach src data)
    | duel src data => exact from_initial (duel_position (t:=t) init reach src data)
    | same eq cause =>
      refine ⟨by change (located t.now).Nodup; rw [eq];exact ih.1,
        by change located t.now ⊆ _; rw [eq];exact ih.2.1,?_⟩
      rcases cause with unchanged|⟨snap,env,e,out,read,kind,run,wrote⟩
      · rw [items,unchanged];exact ih.2.2
      obtain ⟨xs,old,_⟩ := loc_read init reach
      have oldValid := ih.2.2
      rw [items,old] at oldValid
      obtain ⟨ys,rfl,valid⟩ := travel_good (read.trans old) oldValid kind run
      rw [items,wrote]; exact valid
    | arrival proof =>
      obtain ⟨_,old,_⟩ := loc_read init reach
      obtain ⟨_,_,run,look⟩ := proof
      obtain ⟨_,_,e,eq⟩ := arrival_rows (t:=t) old run look
      obtain ⟨ds,ts,rfl,left,right⟩ := entered init reach e
      rw [eq,List.append_assoc]
      have gone := (reachable_dead monotone init reach).1
      have after := ih.temp (fun a m => gone _ m) right
      apply after.student
      rcases left with z|⟨z,fresh,present⟩
      · exact .inl z
      refine .inr ⟨z,?_,present⟩
      rcases right with rfl|⟨rfl,_⟩
      · exact fresh
      · intro bad
        rcases List.mem_cons.mp bad with impossible|oldMem
        · exact (by simp : V.key "卡" "转校生" ≠ V.key "卡" "临时工？") impossible
        · exact fresh oldMem

theorem reachable_position {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Invariant.Position s.now := by
  obtain ⟨single,listed,valid⟩ := valid_table init reach
  obtain ⟨gone,unique⟩ := reachable_dead monotone init reach
  refine ⟨single,fun a m => ⟨listed m,?_⟩,gone,unique,reachable_roles init reach⟩
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,z,rfl,k,whereAt,rfl⟩ := valid _ mem
  exact ⟨_,whereAt,mem⟩

end Rule.Position

namespace Rule.Progress
open Machine

theorem reachable_within {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Within s :=
  fun _ h => (Position.reachable_position init reach).inScope _ h |>.1
end Rule.Progress
