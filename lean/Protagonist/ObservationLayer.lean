import Protagonist.ObservationRelation

namespace Joint.ObservationLayer
open Rule Machine Support ObservationRelation

/-- 同一请求内按来源、原地址、分支槽追溯。续接仍保存完整标签史。 -/
structure Path where
  source : String
  slot : List Nat
  raw : String
  labels : List Label
  base : Nat
  evidence : Option (Lean.Json × State × State)

structure Block where
  layer : Nat
  depth : Nat
  query : Query
  paths : List Path
  external : List (String × List String)

def indices (b : Block) := List.range b.paths.length

def dataAt (b : Block) (i : Nat) := b.paths[i]?.bind Path.evidence

def accepted (b : Block) (i : Nat) :=
  match dataAt b i with
  | none => true
  | some (j,s,t) => (historyTests b.query j s t).all id

def part (b : Block) (i k : Nat) : Domain :=
  let a : Address := ⟨b.layer,k⟩
  let d := match dataAt b k with
    | none => []
    | some (_,_,t) => cursors a b.query.target t
  if k = i then
    if (dataAt b k).isSome then live a d else spare a d "★"
  else spare a d "⊥"

def product : List (String × List String) → List Domain
  | [] => [[]]
  | (x,vs)::xs => vs.flatMap fun v => (product xs).map ((x,v) :: ·)

theorem product_keys {xs : List (String × List String)} {e : Domain}
    (h : e ∈ product xs) : e.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing e with
  | nil => simp [product] at h; subst e; rfl
  | cons x xs ih =>
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
    simp [ih ht]

def tag (b : Block) (i : Nat) : Atom := ("S",Key.encode ⟨b.layer,i,0,none⟩)
def priv (x : Atom) : Atom := ("P" ++ x.1,x.2)
def ext (x : Atom) : Atom := ("E" ++ x.1,x.2)

def row (b : Block) (i : Nat) (e : Domain) : Domain :=
  tag b i :: ((indices b).flatMap (part b i)).map priv ++ e.map ext

def scope (b : Block) :=
  (row b 0 (b.external.map fun x => (x.1,""))).map Prod.fst

theorem part_keys (b : Block) (i k : Nat) :
    (part b i k).map Prod.fst = (part b 0 k).map Prod.fst := by
  unfold part
  dsimp only
  simp only [apply_ite (List.map Prod.fst),live,spare,List.map_cons,List.map_map,
    Function.comp_def,ite_self]

theorem keys (b : Block) (i : Nat) {e : Domain} (he : e ∈ product b.external) :
    (row b i e).map Prod.fst = scope b := by
  have p : ((indices b).flatMap (part b i)).map Prod.fst =
      ((indices b).flatMap (part b 0)).map Prod.fst := by
    simp only [List.map_flatMap,part_keys b i]
  have x := congrArg (List.map ("E" ++ ·)) (product_keys he)
  have y := congrArg (List.map ("P" ++ ·)) p
  simp only [List.map_map,Function.comp_def] at x y
  simp only [scope,row,List.map_append,List.map_cons,List.map_map,Function.comp_def,
    priv,ext,tag,x,y]

theorem unique_tag {b : Block} {i k : Nat} {e : Domain}
    (h : tag b i ∈ row b k e) : i = k := by
  simp [row,tag,priv,ext] at h
  rcases h with h|⟨a,_,h⟩|⟨a,_,h⟩
  · exact congrArg Key.path (Key.unique h)
  · have bad : 'P' :: a.data = ['S'] := congrArg String.data h
    simp at bad
  · have bad : 'E' :: a.data = ['S'] := congrArg String.data h
    simp at bad

def rows (b : Block) (ok : Nat → Bool) :=
  ((indices b).filter ok).flatMap fun i => (product b.external).map (row b i)

theorem member {b : Block} {ok : Nat → Bool} {v : Domain} :
    v ∈ rows b ok ↔ ∃ i, i ∈ indices b ∧ ok i = true ∧
      ∃ e ∈ product b.external, row b i e = v := by
  simp [rows,and_assoc]

def relation (b : Block) : Relation := ⟨"O层",scope b,rows b (accepted b)⟩
def initial (b : Block) : Branch := ⟨(rows b (fun _ => true)).flatten,[]⟩

theorem layer_scoped (b : Block) : Scoped (relation b) := by
  intro v hv x hx
  obtain ⟨i,_,_,e,he,rfl⟩ := member.mp (show v ∈ rows b (accepted b) from hv)
  change x.1 ∈ scope b
  rw [← keys b i he]
  exact List.mem_map_of_mem hx

def result (b : Block) := (propagate [relation b] (initial b)).domain

variable {b : Block} {i : Nat} {e : Domain}

theorem witness (hi : i ∈ indices b) (he : e ∈ product b.external)
    (ok : accepted b i = true) :
    row b i e ⊆ (initial b).domain ∧ ∀ r ∈ [relation b], Models (row b i e) r := by
  constructor
  · exact fun _ hx => List.mem_flatten.mpr ⟨_,member.mpr ⟨i,hi,rfl,e,he,rfl⟩,hx⟩
  · simp only [List.mem_singleton,forall_eq]
    exact row_model (member.mpr ⟨i,hi,ok,e,he,rfl⟩)

theorem stable_row (hi : i ∈ indices b) (he : e ∈ product b.external) :
    row b i e ⊆ result b ↔ accepted b i = true := by
  constructor
  · intro sub
    have m := propagate_stable [relation b] (by simpa using layer_scoped b) (initial b)
      (relation b) (by simp)
    obtain ⟨v,hv,hx,_⟩ := m (tag b i) (sub (by simp [row]))
      (by simp [relation,scope,row,tag])
    obtain ⟨k,_,ok,f,_,rfl⟩ := member.mp (show v ∈ rows b (accepted b) from hv)
    rw [unique_tag hx]
    exact ok
  · intro ok
    obtain ⟨sub,m⟩ := witness hi he ok
    exact (propagate_iff m (initial b)).mpr sub

/-- 每格对应一个出现号和一个共享赋值。read 才判断初见与整史。 -/
def cells (b : Block) : List BuildScan.Cell :=
  (indices b).flatMap fun i => (List.range (product b.external).length).map fun k =>
    (String.mk (put i (put k [])),false)

def readCell (b : Block) (c : BuildScan.Cell) : Option Domain :=
  let (i,rest) := pop c.1.data
  if accepted b i then (product b.external)[(pop rest).1]?.map (row b i) else none

def plan (b : Block) : BuildScan.Plan := ⟨"O层",scope b,cells b,readCell b,"观察不合"⟩

theorem enumerate {α β : Type} (xs : List α) (f : α → β) :
    (List.range xs.length).filterMap (fun k => xs[k]?.map f) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.range_succ_eq_map,List.filterMap_map,Function.comp_def,ih]

theorem built (b : Block) : BuildScan.full (plan b) = relation b := by
  unfold BuildScan.full plan relation cells rows
  dsimp only
  congr 1
  induction indices b with
  | nil => rfl
  | cons i is ih =>
    cases h : accepted b i <;>
      simp [List.filterMap_append,ih,List.filterMap_map,Function.comp_def,readCell,
        pop_put,h,enumerate]

def generate (b : Block) (n : Nat) :=
  BuildScan.finish (BuildScan.advance n (BuildScan.start b.layer (initial b) [plan b]))

theorem restored (b : Block) (n : Nat) :
    generate b n = (initial b,[relation b]) := by
  rw [generate,BuildScan.resume,BuildScan.generate,List.map_singleton,built]

theorem paused (hi : i ∈ indices b) (he : e ∈ product b.external)
    (ok : accepted b i = true) (n x y : Nat) :
    let (d,rs) := generate b n
    row b i e ⊆ (resume rs (pump rs d rs x) y).branch.domain := by
  rw [restored]
  dsimp only
  rw [pump_add]
  obtain ⟨sub,m⟩ := witness hi he ok
  exact pump_safe m sub (List.Subset.refl _) _

theorem scan_safe (hi : i ∈ indices b) (he : e ∈ product b.external)
    (ok : accepted b i = true) (d : Branch) (sub : row b i e ⊆ d.domain)
    (tail : List Relation) (n : Nat) :
    let s := (RowScan.start d (relation b) tail).advance n
    row b i e ⊆ s.old.domain ∧ row b i e ⊆ s.finish.domain := by
  dsimp only
  rw [(RowScan.frozen _ n).1,RowScan.finish_resume,RowScan.finish_eq]
  refine ⟨sub,?_⟩
  dsimp only
  split
  · exact sub
  · exact preserve sub ((witness hi he ok).2 (relation b) (by simp))

def replayData (w : String) (ls : List Label) : Option (Lean.Json × State × State) := do
  let j ← (Lean.Json.parse w).toOption
  let s ← (Flow.beginGame Round.program Round.extra j).toOption
  let t ← (replay Round.program s ls).toOption
  return (j,s,t)

def Path.checked (p : Path) := {p with evidence := replayData p.raw p.labels}

theorem exact_item {p : Path} (hp : b.paths[i]? = some p.checked)
    (he : e ∈ product b.external) {j : Lean.Json} {s t : State}
    (parse : Lean.Json.parse p.raw = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok s)
    (run : replay Round.program s p.labels = .ok t) :
    row b i e ⊆ result b ↔ b.query.agrees j s = true ∧ exactView b.query.target t = true := by
  have hi : i ∈ indices b := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).choose
  rw [stable_row hi he]
  have eq : dataAt b i = some (j,s,t) := by
    simp [dataAt,hp,Path.checked,replayData,parse,init,run,Except.toOption]
  simp only [accepted,eq,historyTests,List.all_eq_true,id_eq,List.forall_mem_cons,tests_eq]
  rfl

theorem unknown (hi : i ∈ indices b) (he : e ∈ product b.external)
    (u : dataAt b i = none) : row b i e ⊆ result b := by
  rw [stable_row hi he]
  simp [accepted,u]


/-- 原串和标签不从行反解。只有同一项的成功重放可用于反向。 -/
theorem original {p : Path} (hp : b.paths[i]? = some p.checked)
    (he : e ∈ product b.external) :
    (∃ j s t, Lean.Json.parse p.raw = .ok j ∧
      Flow.beginGame Round.program Round.extra j = .ok s ∧
      replay Round.program s p.labels = .ok t ∧ row b i e ⊆ result b) ↔
    (∃ j s t, Lean.Json.parse p.raw = .ok j ∧
      (Flow.beginGame Round.program Round.extra j = .ok s ∧ b.query.agrees j s = true) ∧
      replay Round.program s p.labels = .ok t ∧ exactView b.query.target t = true) := by
  constructor
  · rintro ⟨j,s,t,a,c,r,h⟩
    obtain ⟨f,v⟩ := (exact_item hp he a c r).mp h
    exact ⟨j,s,t,a,⟨c,f⟩,r,v⟩
  · rintro ⟨j,s,t,a,⟨c,f⟩,r,v⟩
    exact ⟨j,s,t,a,c,r,(exact_item hp he a c r).mpr ⟨f,v⟩⟩

/-- 只取已受理的查询。缺证位置不读取调用者提供的缓存。 -/
def prepare (l d : Nat) (q : Query) (ps : List (Path × Bool))
    (xs : List (String × List String)) : Option Block :=
  let paths := ps.map fun (p,known) => if known then p.checked else {p with evidence := none}
  let b : Block := ⟨l,d,q,paths,xs⟩
  if paths.all (fun p => p.base ≤ p.labels.length && p.labels.length ≤ p.base + d) &&
      xs.all (fun x => !x.2.isEmpty) && decide (scope b).Nodup then some b else none

theorem total_row {l d q ps xs} (ready : prepare l d q ps xs = some b)
    (he : e ∈ product b.external) (k : Nat) : ((row b k e).map Prod.fst).Nodup := by
  rw [keys b k he]
  unfold prepare at ready
  dsimp only at ready
  split at ready
  · rename_i h
    cases ready
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  · contradiction


theorem position {l d q ps xs p} (ready : prepare l d q ps xs = some b)
    (atPos : ps[i]? = some (p,true)) : b.paths[i]? = some p.checked ∧ b.query = q := by
  unfold prepare at ready
  dsimp only at ready
  split at ready
  · cases ready
    simp [List.getElem?_map,atPos]
  · contradiction

/-- 任一成功边后仍能沿同史到达精确停点时，边两侧均通过同一授权前缀。 -/
theorem successful_edge {s t u : State} {l : Label} {ls : List Label}
    (a : Address) (h : Target) (edge : step Round.program s l = .ok t)
    (tail : replay Round.program t ls = .ok u) (hit : exactView h u = true) :
    survives a h s (tests h s false) ∧ survives a h t (tests h t false) :=
  (ObservationRelation.edge_iff a h edge).mpr (fits_of_replay tail hit)

theorem true_pause {l d q ps xs p} (ready : prepare l d q ps xs = some b)
    (atPos : ps[i]? = some (p,true)) (he : e ∈ product b.external)
    {j : Lean.Json} {s t : State} (parse : Lean.Json.parse p.raw = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok s)
    (run : replay Round.program s p.labels = .ok t)
    (first : q.agrees j s = true) (hit : exactView q.target t = true) (n x y : Nat) :
    let (seeded,rs) := generate b n
    row b i e ⊆ (resume rs (pump rs seeded rs x) y).branch.domain := by
  obtain ⟨hp,rfl⟩ := position ready atPos
  have hi : i ∈ indices b := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).choose
  exact paused hi he ((stable_row hi he).mp
    ((exact_item hp he parse init run).mpr ⟨first,hit⟩)) n x y

end Joint.ObservationLayer
