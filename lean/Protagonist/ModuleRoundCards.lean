import Protagonist.ModuleRoundAttach

/-! 公开附着精确区分库存、卡与版图。对未进入轮初提交的前缀不推测后续选择。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}
variable {size : Nat} {pick : Option String} {zones : List String} {p : Panel} {row : Row}


def Placed (row : Row) (size : Nat) (pick : Option String) (zones : List String) :=
  row.lookup "attached" = some (placesOf (basePlaces size pick ++ zones.map (V.key "位置")))

def outsideBoard (x : String × Nat) := !Make.boards.contains x.1
def onlyCards (p : Panel) := p.attached.filter outsideBoard
def cardsValid (g : Input) (e : Section) (p : Panel) :=
  let cards := onlyCards p
  cards.length == (if mzNeeded g e then 1 else 0) && cards.all (fun (a,n) => n == 1 && (candidates e).contains a)

theorem distinct {α β : Type} {l : List α} {f : α → β} (h : (l.map f).Nodup) :
    l.Nodup := by
  exact List.Pairwise.imp (fun _ eq => by subst_vars;contradiction) (List.pairwise_map.mp h)

theorem singleton {α : Type} {xs : List α} {x : α} (h : xs.Nodup)
    (mem : ∀ y, y ∈ xs ↔ y = x) : xs = [x] := by
  cases xs with
  | nil => exact False.elim (List.not_mem_nil ((mem x).mpr rfl))
  | cons a xs =>
    have eq := (mem a).mp (.head _)
    subst a
    have empty : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y inside =>
      (List.nodup_cons.mp h).1 (((mem _).mp (.tail _ inside)) ▸ inside))
    rw [empty]

theorem valid_place (c : String) (m : c ∈ characterNames) :
    c ≠ "库存" ∧ c ∉ Make.boards :=
  (by decide +kernel : ∀ a ∈ characterNames, a ≠ "库存" ∧ a ∉ Make.boards) c m

theorem chosen_name (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) (chosen : Chosen g e pick) :
    ∀ c ∈ pick.toList, c ∈ characterNames := by
  obtain ⟨_,board⟩ := open_inputs dec init b
  intro c m
  unfold Chosen at chosen
  split at chosen
  · obtain ⟨_,mem,rfl⟩ := chosen
    cases List.mem_singleton.mp m
    exact board.valid _ (board.same.symm.subset (List.mem_filter.mp mem).1)
  · subst pick;contradiction

theorem card_read (raw : Placed row size pick zones) (sync : Supplies row p)
    (boards : ∀ z ∈ zones, z ∈ Make.boards) (valid : ∀ c ∈ pick.toList, c ∈ characterNames)
    (c : String) (n : Nat) :
    (c,n) ∈ onlyCards p ↔ pick = some c ∧ n = 1 := by
  rw [onlyCards,List.mem_filter,sync.at_host,outsideBoard,Bool.not_eq_true',
    Bool.eq_false_iff,Ne,List.contains_iff_mem]
  by_cases present : c ∈ Make.boards
  · have ne : pick ≠ some c := by
      intro eq;subst pick;exact (valid_place c (valid _ (.head _))).2 present
    simp [present,ne]
  have absent : (zones.map (V.key "位置")).count (.key "位置" c) = 0 := by
    rw [List.count_eq_zero]
    intro m
    obtain ⟨_,inside,eq⟩ := List.mem_map.mp m
    exact present ((V.key.inj eq).2 ▸ boards _ inside)
  by_cases sealed : c = "库存"
  · have ne : pick ≠ some c := by
      intro eq;subst pick;exact (valid_place c (valid _ (.head _))).1 sealed
    rw [hosts,if_pos sealed]
    simp [ne];omega
  unfold Placed at raw
  rw [hosts,if_neg sealed,Invariant.items,raw]
  simp only [placesOf,basePlaces,inventory,List.count_append,absent,List.count_replicate,
    beq_iff_eq,V.key.injEq,Ne.symm sealed,true_and,if_false,Nat.zero_add,Nat.add_zero]
  cases pick with
  | none => simp [locationsOf];omega
  | some b =>
    by_cases eq : b = c <;> simp [locationsOf,eq,present] <;> try omega

theorem cards_checked (raw : Placed row size pick zones) (sync : Supplies row p)
    (boards : ∀ z ∈ zones, z ∈ Make.boards) (valid : ∀ c ∈ pick.toList, c ∈ characterNames)
    (selected : Chosen g e pick) : cardsValid g e p = true := by
  have mem := card_read raw sync boards valid
  unfold Chosen at selected
  split at selected
  · rename_i yes
    obtain ⟨c,inside,rfl⟩ := selected
    have nodup : (onlyCards p).Nodup := (distinct sync.positive.2.single).sublist List.filter_sublist
    have full : onlyCards p = [(c,1)] := singleton nodup (by
      rintro ⟨x,n⟩;rw [mem];simp [eq_comm])
    simp [cardsValid,full,yes,inside]
  · rename_i no
    subst pick
    have nil : onlyCards p = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      rintro ⟨x,n⟩;rw [mem];simp)
    simp [cardsValid,nil,no]

end Joint.ModuleSupport.Delta.StartRound
