import Protagonist.PlotPanel
import Protagonist.ModulePanelHead

/-! F4 每一列的双向读取。从实际 eval 的整表定向找到对应子式，
    并将该子式实际产生的每格送回同一张表。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space.Cost
open Joint.ModuleSupport.Delta
set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

def groups := [["轮"],["日"],["阶段"],["队长"],["领地"],["槽"],["世界"],["角色"],["实物"],
  ["放置","已用","除外"],["附着"],["封锁"],["标志"]]
def tagged (w : Rule.View) := (panelParts w).zip groups

theorem parts_mapped (w : Rule.View) : (tagged w).map Prod.fst = panelParts w := rfl

theorem each_label (w : Rule.View) : ∀ part ∈ tagged w, headOnly part.2 part.1 := by
  simp only [tagged,panelParts,groups,List.zip,List.zipWith,List.mem_cons,List.not_mem_nil,
    or_false,List.foldr,List.map,History.whenSome,History.cell,Deal.fields]
  intro part mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only
  all_goals
    repeat' first | apply head_cat | apply head_nil | apply head_cond | apply head_flat |
      apply head_literal | apply head_if | decide

def pieces (es : List E) := es.foldr E.cat (E.empty .seq History.rowT)

theorem part_reverse {lib s env xs es k u} (run : eval lib s env (pieces es) = .ok xs)
    (member : Has (cell (k,u)) xs) :
    ∃ e ∈ es, ∃ out, eval lib s env e = .ok out ∧ Has (cell (k,u)) out := by
  induction es generalizing xs with
  | nil =>
    obtain ⟨_,bad,_⟩ := head_nil (allowed:=[]) run member
    exact False.elim (List.not_mem_nil bad)
  | cons e es ih =>
    rcases Agree.from_cat run member with ⟨_,first,found⟩ | ⟨_,tail,hit⟩
    · exact ⟨e,List.mem_cons_self ..,_,first,found⟩
    obtain ⟨e,m,rest⟩ := ih tail hit
    exact ⟨e,List.mem_cons_of_mem _ m,rest⟩

theorem part_forward {lib s env xs es e} (run : eval lib s env (pieces es) = .ok xs)
    (member : e ∈ es) :
    ∃ out, eval lib s env e = .ok out ∧ ∀ x, Has x out → Has x xs := by
  induction es generalizing xs with
  | nil => contradiction
  | cons a es ih =>
    rw [pieces,List.foldr_cons,E.cat,eval.eq_5] at run
    obtain ⟨_,read,r⟩ := ok_bind run
    obtain ⟨_,next,joined⟩ := ok_bind r
    rcases List.mem_cons.mp member with rfl|tail
    · exact ⟨_,read,fun _ m => append_has joined (.inl m)⟩
    obtain ⟨_,part,ok⟩ := ih next tail
    exact ⟨_,part,fun _ m => append_has joined (.inr (ok _ m))⟩

theorem cell_member {k v xs} : Has (cell (k,v)) (table xs) ↔ (k,v) ∈ xs := by
  refine ⟨?_,fun inside => ⟨_,_,_,rfl,List.mem_map_of_mem inside⟩⟩
  rintro ⟨_,_,_,eq,mem⟩
  cases eq
  obtain ⟨⟨a,b⟩,found,same⟩ := List.mem_map.mp mem
  have left : a = k := words_inj (V.pair.inj same).1
  have right : b = v := words_inj (V.pair.inj same).2
  exact left ▸ right ▸ found

def partFor (w : Rule.View) (tag : String) (expr : E) :=
  expr ∈ panelParts w ∧ ∀ p ∈ tagged w, tag ∈ p.2 → p.1 = expr

theorem at_part {post w xs tag e} (display : Display post w xs) (valid : partFor w tag e) :
    ∃ lib out, eval lib (Rule.Source.view post) ModuleSupport.Origin.unitEnv e = .ok out ∧
      ∀ (k v : Coord), k.head? = some tag → ((k,v) ∈ xs ↔ Has (cell (k,v)) out) := by
  obtain ⟨lib,run⟩ := display
  rw [parts_eq] at run
  obtain ⟨out,computed,kept⟩ := part_forward run valid.1
  refine ⟨lib,out,computed,fun k v label => ⟨?_,fun hit => cell_member.mp (kept _ hit)⟩⟩
  intro member
  obtain ⟨x,part,_,read,hit⟩ := part_reverse run (cell_member.mpr member)
  rw [← parts_mapped] at part
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp part
  obtain ⟨h,allowed,head⟩ := each_label w p m read hit
  have same := Option.some.inj (head.symm.trans label)
  subst h
  rw [valid.2 p m allowed,computed] at read
  cases read
  exact hit

theorem part_index (w : Rule.View) {tag : String} {i : Nat}
    (range : i < groups.length)
    (unique : ∀ j : Fin groups.length, tag ∈ groups[j] → j.val = i) :
    partFor w tag ((panelParts w)[i]'(by exact range)) := by
  refine ⟨List.getElem_mem ..,?_⟩
  intro p m present
  obtain ⟨j,inside,eq⟩ := List.mem_iff_getElem.mp m
  subst p
  simp only [tagged,List.getElem_zip] at present ⊢
  have size : j < groups.length := Nat.lt_of_lt_of_le inside (by simp [tagged,Nat.min_le_right])
  have fixed := unique ⟨j,size⟩ present
  change j = i at fixed
  simp [fixed]

theorem territory_part (w : Rule.View) : partFor w "领地" ((panelParts w)[4]'(by exact (by decide : 4 < 13))) :=
  part_index (i:=4) w (by decide) (by decide +kernel)
theorem location_part (w : Rule.View) : partFor w "角色" ((panelParts w)[7]'(by exact (by decide : 7 < 13))) :=
  part_index (i:=7) w (by decide) (by decide +kernel)
theorem token_part (w : Rule.View) : partFor w "实物" ((panelParts w)[8]'(by exact (by decide : 8 < 13))) :=
  part_index (i:=8) w (by decide) (by decide +kernel)
theorem attached_part (w : Rule.View) : partFor w "附着" ((panelParts w)[10]'(by exact (by decide : 10 < 13))) :=
  part_index (i:=10) w (by decide) (by decide +kernel)

theorem value_of {xs : Grid} {key v : Coord} (member : (key,v) ∈ xs)
    (agree : ∀ u, (key,u) ∈ xs → u = v) : value xs key = v := by
  suffices ∀ last, xs.foldl (take key) last = v from this _
  intro last
  induction xs generalizing last with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldl_cons]
    have tail := fun u m => agree u (List.mem_cons_of_mem x m)
    rcases List.mem_cons.mp member with rfl|later
    · rcases value_mem xs key (take key last (key,v)) with fixed|hit
      · simpa [take] using fixed
      · exact tail _ hit
    · exact ih later tail _

theorem changed_key {xs ys : Grid} {ks : List Coord}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    {k : Coord} (different : value xs k ≠ value ys k) :
    canonRow (report ys k) ∈ changedRows xs ys ks := by
  refine changed_iff.mpr ⟨_,(keys k).mpr ?_,different,rfl⟩
  rcases value_mem xs k ["撤下"] with left|x
  · rcases value_mem ys k ["撤下"] with right|y
    · exact False.elim (different (left.trans right.symm))
    · exact List.mem_map_of_mem (f:=Prod.fst) (List.mem_append_right _ y)
  · exact List.mem_map_of_mem (f:=Prod.fst) (List.mem_append_left _ x)

end Joint.Plot
