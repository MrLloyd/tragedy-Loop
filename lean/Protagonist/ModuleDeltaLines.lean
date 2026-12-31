import Protagonist.ModuleGrid

/-! 只有整格无分号时才能将 F4 差分的序列化与公开格逐行反解。
    第一次拆行之后保留标志规范化、整格排序，再验证第二次拆行。 -/
namespace Joint.ModuleSupport.Delta
open Rule Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def pack (xs : List Coord) := xs.flatMap (· ++ [";"])
def feed (acc : List Coord × Coord) (x : String) :=
  if x == ";" then (acc.2.reverse :: acc.1,[]) else (acc.1,x::acc.2)
def intact (rs : List Coord) := ∀ r ∈ rs, ";" ∉ r

theorem feed_words {xs : Coord} (clean : ";" ∉ xs) (rows : List Coord) (last : Coord) :
    xs.foldl feed (rows,last) = (rows,xs.reverse ++ last) := by
  induction xs generalizing last with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ne,h⟩ := (show ";" ≠ a ∧ ";" ∉ xs by simpa using clean)
    simp [List.foldl_cons,feed,Ne.symm ne,ih h]

theorem feed_rows {rs : List Coord} (clean : intact rs) (rows : List Coord) :
    (pack rs).foldl feed (rows,[]) = (rs.reverse ++ rows,[]) := by
  induction rs generalizing rows with
  | nil => simp [pack]
  | cons x xs ih =>
    have tail : intact xs := fun r m => clean r (List.mem_cons_of_mem _ m)
    change ((x ++ [";"]) ++ pack xs).foldl _ _ = _
    rw [List.foldl_append,List.foldl_append,feed_words (clean x List.mem_cons_self)]
    simp [feed,ih tail]

theorem unpack {rs : List Coord} (clean : intact rs) : panelRows (pack rs) = rs := by
  change (match (pack rs).foldl feed ([],[]) with
    | (a,b) => if b.isEmpty then a.reverse else a.reverse ++ [b.reverse]) = _
  rw [feed_rows clean]
  simp

theorem canon_intact {rs : List Coord} (clean : intact rs) :
    intact (ordered (rs.map canonRow)) := by
  intro r mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp mem)
  have safe := clean _ h
  unfold canonRow
  split
  · simpa only [List.mem_cons,List.mem_mergeSort] using safe
  · exact safe

def plain (xs ys : Grid) (ks : List Coord) :=
  (ks.filter (fun k => decide (value xs k ≠ value ys k))).map (report ys)
def changedRows (xs ys : Grid) (ks : List Coord) := ordered ((plain xs ys ks).map canonRow)

theorem packed (xs ys : Grid) (ks : List Coord) : stream xs ys ks = pack (plain xs ys ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change line xs ys k ++ stream xs ys ks = _
    rw [ih]
    by_cases eq : value xs k = value ys k <;> simp [pack,line,plain,eq]

theorem changed_iff {xs ys : Grid} {ks : List Coord} {r : Coord} :
    r ∈ changedRows xs ys ks ↔
      ∃ k ∈ ks, value xs k ≠ value ys k ∧ r = canonRow (report ys k) := by
  unfold changedRows ordered plain
  rw [List.mem_mergeSort]
  constructor
  · intro mem
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp m
    exact ⟨k,(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2,rfl⟩
  · rintro ⟨k,h,ne,rfl⟩
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,decide_eq_true ne⟩))

def Clean (xs : Grid) := ∀ k v, (k,v) ∈ xs → ";" ∉ k ∧ ";" ∉ v

theorem value_mem (xs : Grid) (key last : Coord) :
    xs.foldl (take key) last = last ∨ (key,xs.foldl (take key) last) ∈ xs := by
  induction xs generalizing last with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases ih (take key last x) with h|h
    · rw [h]
      by_cases eq : x.1 = key
      · right
        subst key
        simp [take]
      · exact Or.inl (by simp [take,eq])
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem value_safe {xs : Grid} (clean : Clean xs) (k : Coord) : ";" ∉ value xs k := by
  rcases value_mem xs k ["撤下"] with e|m
  · rw [value,e];decide
  · exact (clean _ _ m).2

theorem plain_intact {xs ys : Grid} {ks : List Coord}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (x : Clean xs) (y : Clean ys) : intact (plain xs ys ks) := by
  intro r mem
  obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp ((keys k).mp (List.mem_filter.mp hit).1)
  have clean : ";" ∉ a := (List.mem_append.mp m).elim (fun h => (x a b h).1) (fun h => (y a b h).1)
  simpa [report,clean] using value_safe y a

theorem report_shape {a : String} {xs ys : Grid} {ks : List Coord}
    (seat : a ∈ who) (clean : intact (plain xs ys ks)) :
    (col a (delivered (stream xs ys ks)) = [] ∧ changedRows xs ys ks = []) ∨
    ∃ args, col a (delivered (stream xs ys ks)) = [("盘面",args)] ∧
      panelRows args = changedRows xs ys ks := by
  rw [packed]
  by_cases nil : pack (plain xs ys ks) = []
  · have empty := unpack clean
    rw [nil] at empty
    left
    rw [nil,changedRows,← empty]
    exact ⟨rfl,by simp [ordered,panelRows]⟩
  · right
    refine ⟨pack (changedRows xs ys ks),?_,unpack (canon_intact clean)⟩
    simp only [delivered,if_neg nil,col,Machine.project,List.filter_cons,List.contains_iff_mem.mpr seat,
      ↓reduceIte,List.filter_nil,List.map_cons,List.map_nil]
    change [("盘面",pack (ordered ((panelRows (pack (plain xs ys ks))).map canonRow)))] = _
    rw [unpack clean]
    rfl

theorem visible_cases {j root s u l a}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Machine.Reach Round.program root s) (ran : Machine.step Round.program s l = .ok u)
    (seat : a ∈ who) :
    ∃ post xs ys ks pre tail, post.frozen = s.now ∧ post.now = u.now ∧
      Display post .frozen xs ∧ Display post .now ys ∧
      (∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) ∧
      QuietMsgs pre ∧ QuietMsgs tail ∧
      (Clean xs → Clean ys →
       (visible u a = visible s a ++ (pre ++ tail) ∧ changedRows xs ys ks = []) ∨
       ∃ args, visible u a = visible s a ++ (pre ++ ("盘面",args)::tail) ∧
         panelRows args = changedRows xs ys ks) := by
  obtain ⟨p,x,y,k,pre,tail,before,after,xs,ys,keys,quiet1,quiet2,eq⟩ :=
    visible_step init reach ran a
  refine ⟨p,x,y,k,pre,tail,before,after,xs,ys,keys,quiet1,quiet2,?_⟩
  intro safe1 safe2
  rcases report_shape seat (plain_intact keys safe1 safe2) with ⟨nil,empty⟩|⟨args,one,same⟩
  · exact Or.inl ⟨by simpa only [nil,List.append_nil] using eq,empty⟩
  · exact Or.inr ⟨args,by simpa [one] using eq,same⟩

end Joint.ModuleSupport.Delta
