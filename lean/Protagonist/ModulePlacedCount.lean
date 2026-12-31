import Protagonist.ModulePlacedCells

/-! 排序不增删格。暗置数量既等于公开的 J 格数，也等于原右列的单射长度。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Zone Joint.Plot Origin
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def coverBack : Coord → Option String
  | ["放置","J",a,"=","背"] => some a
  | _ => none

theorem back_iff {r a} : coverBack r = some a ↔ r = ["放置","J",a,"=","背"] := by
  constructor
  · intro eq;unfold coverBack at eq
    split at eq
    · cases eq;rfl
    · contradiction
  · rintro rfl;rfl

theorem back_key {xs ys r t k a} {ks : List Coord} (old : LaidGrid r xs) (new : LaidGrid t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (inside : k ∈ ks)
    (hit : coverBack (canonRow (report ys k)) = some a) : k = ["放置","J",a] := by
  have printed := back_iff.mp hit
  have header : (canonRow (report ys k)).head? = some "放置" := by rw [printed];rfl
  rw [head_canon] at header
  have first : k.head? = some "放置" := by
    cases k with
    | nil => exact False.elim ((by decide : "=" ≠ "放置") (Option.some.inj header))
    | cons _ _ => exact header
  have size : k.length = 3 := by
    obtain ⟨⟨_,_⟩,m,rfl⟩ := List.mem_map.mp ((keys k).mp inside)
    exact (List.mem_append.mp m).elim (fun m => old.arity _ _ m first) (fun m => new.arity _ _ m first)
  rw [report,canonical_head first (by decide),List.append_assoc] at printed
  have eq := congrArg (List.take 3) printed
  rw [← size,List.take_left,size] at eq
  exact eq

theorem back_unique {xs ys ks r t} (old : LaidGrid r xs) (new : LaidGrid t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (once : ks.Nodup) : ((changedRows xs ys ks).filterMap coverBack).Nodup := by
  refine ((List.mergeSort_perm _ _).symm.filterMap _).nodup ?_
  unfold plain
  generalize eq : ks.filter _ = names
  have single : names.Nodup := by rw [← eq];exact List.filter_sublist.nodup once
  have sub : names ⊆ ks := by rw [← eq];exact List.filter_sublist.subset
  clear eq
  induction names with
  | nil => exact List.nodup_nil
  | cons k tail ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp single
    have subTail : tail ⊆ ks := fun _ m => sub (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.map_cons,List.filterMap_cons]
    split
    · exact ih more subTail
    · rename_i a h
      refine List.nodup_cons.mpr ⟨?_,ih more subTail⟩
      intro m
      obtain ⟨_,seen,e⟩ := List.mem_filterMap.mp m
      obtain ⟨_,inner,rfl⟩ := List.mem_map.mp seen
      obtain ⟨j,member,rfl⟩ := List.mem_map.mp inner
      exact fresh (((back_key old new keys (subTail member) e).trans
        (back_key old new keys (sub (List.mem_cons_self ..)) h).symm) ▸ member)


theorem count_once {α : Type} [DecidableEq α] {xs : List α}
    (h : xs.Nodup) {a} (m : a ∈ xs) : xs.count a = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨ne,sub⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    rcases List.mem_cons.mp m with rfl|inside
    · simp [List.count_eq_zero_of_not_mem ne]
    · have apart : x ≠ a := fun eq => ne (eq.symm ▸ inside)
      simp [apart,ih sub inside]

theorem by_members {α : Type} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (b : ys.Nodup) (same : ∀ k, k ∈ xs ↔ k ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases m : k ∈ xs
  · rw [count_once a m,count_once b ((same k).mp m)]
  · rw [List.count_eq_zero_of_not_mem m,List.count_eq_zero_of_not_mem (mt (same k).mpr m)]


theorem back_pos {xs ys ks r t} (old : LaidGrid r xs) (new : LaidGrid t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (clear : Zone.Clear (Invariant.items r "zones")) (a : String) :
    a ∈ (changedRows xs ys ks).filterMap coverBack ↔ laid (Invariant.items t "zones") "J" a := by
  constructor
  · intro mem
    obtain ⟨_,seen,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨k,inside,_,rfl⟩ := changed_iff.mp seen
    obtain rfl := back_key old new keys inside hit
    have row := back_iff.mp hit
    rw [report,canonical_head (tag:="放置") rfl (by decide)] at row
    apply (new.back a).mp
    exact List.append_cancel_left (as:=["放置","J",a,"="]) row
  · intro shown
    have changed : value xs ["放置","J",a] ≠ value ys ["放置","J",a] := by
      intro eq
      obtain ⟨id,_,mem⟩ := (old.back a).mp (eq.trans ((new.back a).mpr shown))
      exact clear _ _ _ mem
    refine List.mem_filterMap.mpr ⟨_,changed_key keys changed,?_⟩
    rw [report,canonical_head (tag:="放置") rfl (by decide),(new.back a).mpr shown]
    rfl

theorem exposed {j first s t a r xs ys left right places}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (prev : Reach Round.program first s) (next : Reach Round.program first t)
    (pc : s.pc = pcAt "后手放置") (dest : t.pc = pcAt "放置0")
    (before : Rule.Deal.Evidence.Holds (snapshot s) xs)
    (after : Rule.Deal.Evidence.Holds (snapshot t) ys)
    (choice : Zone.Choice xs "J" left right places)
    (move : Along (SentRow left right) (xs.map Token.value) (ys.map Token.value))
    (typed : ∀ v ∈ right, ∃ k, v = V.key "位置" k)
    (seen : SeenPanel s t a r) :
    (((panelRows r.msg.2).filterMap coverBack).map (V.key "位置")).Perm right := by
  obtain ⟨snap,b,c,ks,old,new,x,y,keys,once,rows⟩ := seen.grid
  have blank := (traced init prev).2 _ pc
  have clear := (blank.1 (by decide)).1
  have dark := ((traced init next).2 _ dest).2 (by decide)
  have fst := before_reveal init prev (blank.2 (by decide)) (by decide) x old
  have snd := before_reveal init next dark (by decide) y new
  rw [rows]
  apply by_members _ choice.unique
  · intro z
    rw [List.mem_map]
    have same (u : String) : u ∈ (changedRows b c ks).filterMap coverBack ↔
        V.key "位置" u ∈ right := by
      rw [back_pos fst snd keys clear,read_zone after]
      rw [read_zone before] at clear
      exact laid_after clear choice move u
    constructor
    · rintro ⟨u,m,rfl⟩
      exact (same _).mp m
    · intro m
      obtain ⟨u,rfl⟩ := typed _ m
      exact ⟨_,(same _).mpr m,rfl⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun h e => h (V.key.inj e).2) (back_unique fst snd keys once))

end Joint.ModuleSupport.Delta
