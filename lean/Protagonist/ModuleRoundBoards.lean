import Protagonist.ModuleRoundAccount

/-! 版图区按位置统计实际提交重数。按区域去重只作用于读盘的键，
    不能把同区的两种附身折成同一个见证。 -/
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

variable {aKey zone person : String} {tableRow actor : V}


variable {c : Context} {p : Scope} {size : Nat} {pick : Option String}
  {jobs : List (String × String)} {guard : E} {dest : Exit}

def onlyBoards (p : Panel) := p.attached.filter (fun (a,_) => Make.boards.contains a)

theorem placed_count (zones : List String) (area : String) :
    (zones.map (V.key "位置")).count (.key "位置" area) = zones.count area := by
  induction zones with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,V.key.injEq,true_and]

theorem board_read {row : Row} {b : Panel} {zones : List String}
    (raw : Placed row size pick zones) (sync : Supplies row b)
    (valid : ∀ c ∈ pick.toList, c ∈ characterNames)
    (x : String × Nat) (mem : x ∈ onlyBoards b) : 0 < x.2 ∧ zones.count x.1 = x.2 := by
  rcases x with ⟨area,n⟩
  obtain ⟨whereAt,board⟩ := List.mem_filter.mp mem
  have yes : area ∈ Make.boards := List.contains_iff_mem.mp board
  have free : area ≠ "库存" := fun eq => (by decide : "库存" ∉ Make.boards) (eq ▸ yes)
  obtain ⟨pos,shown⟩ := (sync.at_host area n).mp whereAt
  refine ⟨pos,?_⟩
  unfold Placed at raw
  rw [hosts,if_neg free,Invariant.items,raw] at shown
  simp only [placesOf,basePlaces,inventory,List.count_append,placed_count,List.count_replicate,
    beq_iff_eq,V.key.injEq,Ne.symm free,true_and,if_false,Nat.zero_add] at shown
  cases pick with
  | none => simpa [locationsOf] using shown
  | some a =>
    have ne : a ≠ area := fun eq => (valid_place a (valid _ (.head _))).2 (eq ▸ yes)
    simpa [locationsOf,ne] using shown

def tallies (areas keys : List String) := (keys.map (fun k => areas.count k)).sum

theorem add_count (areas keys : List String) (a : String) :
    tallies (a :: areas) keys = tallies areas keys + keys.count a := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [tallies,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,List.count_cons (a:=k),List.count_cons (a:=a) (b:=k)]
    simp only [beq_iff_eq,eq_comm (a:=k) (b:=a)]
    omega

theorem sum_bound (areas keys : List String) (unique : keys.Nodup) :
    tallies areas keys ≤ areas.length := by
  have bound (a : String) : keys.count a ≤ 1 := by
    by_cases m : a ∈ keys
    · have one := InitialZone.unique_row unique m
      rw [List.count_eq_countP,List.countP_eq_length_filter,one]
      exact Nat.le_refl 1
    · rw [List.count_eq_zero.mpr m];decide
  induction areas with
  | nil =>
    clear bound
    induction keys <;> simp_all [tallies]
  | cons a xs ih =>
    rw [add_count,List.length_cons]
    exact Nat.add_le_add ih (bound a)

theorem read_bound {b : Panel} {row : Row} {zones : List String} (sync : Supplies row b)
    (raw : Placed row size pick zones) (valid : ∀ c ∈ pick.toList, c ∈ characterNames) :
    ((onlyBoards b).map Prod.snd).sum ≤ zones.length := by
  have nd := sync.positive.2.single.sublist (List.Sublist.map Prod.fst
    (show (onlyBoards b).Sublist b.attached from List.filter_sublist))
  have eq : (onlyBoards b).map Prod.snd =
      ((onlyBoards b).map Prod.fst).map (fun k => zones.count k) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x m => (board_read raw sync valid x m).2.symm)
  rw [eq]
  exact sum_bound _ _ nd



theorem Register.sizes (h : Register c p e jobs) :
    jobs.length ≤ (p.plan.y == "HSA.R3").toNat + (p.plan.x.contains "HSA.R12").toNat ∧
    (2 ≤ jobs.length → ∃ ghost witch : String × String, ghost.1 = "HSA.R3" ∧ witch.1 = "HSA.R12" ∧ (jobs = [ghost,witch] ∨ jobs = [witch,ghost])) := by
  cases jobs with
  | nil => simp
  | cons x xs =>
    have first := (h.source x (.head _)).2
    cases xs with
    | nil =>
      refine ⟨?_,by simp⟩
      rcases first with ⟨_,yes,_⟩|⟨_,yes,_⟩ <;> rw [yes] <;> simp
    | cons y ys =>
      have second := (h.source y (.tail _ (.head _))).2
      have unique := h.unique
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at unique
      have both : (p.plan.y == "HSA.R3") = true ∧ p.plan.x.contains "HSA.R12" = true ∧
          ((x.1 = "HSA.R3" ∧ y.1 = "HSA.R12") ∨ (x.1 = "HSA.R12" ∧ y.1 = "HSA.R3")) := by
        rcases first with ⟨a,ha,_⟩|⟨a,ha,_⟩ <;> rcases second with ⟨b,hb,_⟩|⟨b,hb,_⟩
        · exact False.elim (unique.1.1 (a.trans b.symm))
        · exact ⟨ha,hb,.inl ⟨a,b⟩⟩
        · exact ⟨hb,ha,.inr ⟨a,b⟩⟩
        · exact False.elim (unique.1.1 (a.trans b.symm))
      have nil : ys = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro pair mem
        have key := List.mem_map_of_mem (f:=Prod.fst) mem
        have row := (h.source pair (.tail _ (.tail _ mem))).2
        rcases both.2.2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases row with ⟨eq,_⟩|⟨eq,_⟩
        · exact unique.1.2 ((eq.trans a.symm) ▸ key)
        · exact unique.2.1 ((eq.trans b.symm) ▸ key)
        · exact unique.2.1 ((eq.trans b.symm) ▸ key)
        · exact unique.1.2 ((eq.trans a.symm) ▸ key)
      subst ys
      exact ⟨by rw [both.1,both.2.1];exact Nat.le_refl 2,fun _ => both.2.2.elim (fun pair => ⟨x,y,pair.1,pair.2,.inl rfl⟩) (fun pair => ⟨y,x,pair.2,pair.1,.inr rfl⟩)⟩


theorem Register.boards (h : Register c p e jobs) :
    ∀ area ∈ jobs.map Prod.snd, area ∈ Make.boards := by
  intro area m
  obtain ⟨pair,inside,rfl⟩ := List.mem_map.mp m
  exact (h.source _ inside).1

theorem Register.select (h : Register c p e jobs)
    (x : String × Nat) (known : 0 < x.2 ∧ (jobs.map Prod.snd).count x.1 = x.2) :
    if x.2 == 1 then Origins.Selected (Origins.host c p e x.1 "")
      else Origins.Selected (Origins.host c p e x.1 "鬼魂") ∧
        Origins.Selected (Origins.host c p e x.1 "魔女") := by
  split
  · have existsKey := List.count_pos_iff.mp (known.2.symm ▸ known.1 :
      0 < (jobs.map Prod.snd).count x.1)
    obtain ⟨j,inside,eq⟩ := List.mem_map.mp existsKey
    rw [← eq]
    exact (h.source _ inside).selected (by simp)
  rename_i large
  have two : 2 ≤ x.2 := by
    have ne := mt beq_iff_eq.mpr large
    have positive := known.1
    omega
  have enough : 2 ≤ jobs.length := by
    rw [← known.2] at two
    exact Nat.le_trans two (by simpa using (List.count_le_length (a:=x.1) (l:=jobs.map Prod.snd)))
  obtain ⟨ghost,witch,gkey,wkey,pair⟩ := h.sizes.2 enough
  have length : jobs.length = 2 := by rcases pair with eq|eq <;> rw [eq] <;> rfl
  have all : ∀ y ∈ jobs.map Prod.snd, x.1 = y :=
    List.count_eq_length.mp (by
      have bound : (jobs.map Prod.snd).count x.1 ≤ (jobs.map Prod.snd).length := List.count_le_length
      rw [List.length_map,length] at bound ⊢
      omega)
  have gmem : ghost ∈ jobs := by rcases pair with eq|eq <;> simp [eq]
  have wmem : witch ∈ jobs := by rcases pair with eq|eq <;> simp [eq]
  constructor
  · rw [all _ (List.mem_map_of_mem (f:=Prod.snd) gmem)]
    exact (h.source _ gmem).selected (by rw [gkey];decide)
  · rw [all _ (List.mem_map_of_mem (f:=Prod.snd) wmem)]
    exact (h.source _ wmem).selected (by rw [wkey];decide)

def BoardsOK (c : Context) (p : Scope) (e : Section) (b : Panel) :=
  let bs := onlyBoards b
  (if bs.isEmpty then True else decide ((bs.map Prod.snd).sum ≤
      (p.plan.y == "HSA.R3").toNat + (p.plan.x.contains "HSA.R12").toNat) = true) ∧
  ∀ x ∈ bs, if x.2 == 1 then Origins.Selected (Origins.host c p e x.1 "")
      else Origins.Selected (Origins.host c p e x.1 "鬼魂") ∧
        Origins.Selected (Origins.host c p e x.1 "魔女")

theorem boards_checked {b : Panel} {row : Row} (sync : Supplies row b)
    (h : Register c p e jobs) (raw : Placed row size pick (jobs.map Prod.snd))
    (valid : ∀ c ∈ pick.toList, c ∈ characterNames) : BoardsOK c p e b := by
  refine ⟨?_,fun x m => h.select x (board_read raw sync valid x m)⟩
  split
  · trivial
  · apply decide_eq_true
    have bound := read_bound sync raw valid
    rw [List.length_map] at bound
    exact Nat.le_trans bound h.sizes.1

end Joint.ModuleSupport.Delta.StartRound
