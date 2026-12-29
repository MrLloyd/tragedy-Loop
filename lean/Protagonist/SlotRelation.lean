import Protagonist.ObservationLayer

namespace Joint.SlotRelation
open Rule Support ObservationRelation
open ObservationLayer (product product_keys enumerate ext)

def civilian : Slot := ⟨"平民",none,[]⟩

structure Input where
  roster : Make.Roster
  p : Structure
  allowed : AllowSlot

namespace Input
variable (g : Input)
def names := g.roster.board.map Prod.fst
def cards := g.names.filter Make.ordinary
def stock := g.p.slots ++ List.replicate (g.cards.length - g.p.slots.length) civilian
def domains := g.cards.map fun a =>
  (a,g.stock.filter fun v => g.allowed g.p.y g.p.x a v.front v.back)
def sorted := g.domains.mergeSort fun a b => a.2.length ≤ b.2.length
def graph := g.sorted.map Prod.snd

/-- 展开到 assign 调用处，含外卡和复制的原拼接次序。 -/
theorem roles_eq {α : Type} (shrink : Bool) (other : Unit → Family α) :
    Make.roles g.roster g.p g.allowed shrink other =
    let outside := if g.names.contains "局外人" then g.p.outsiders.map fun k =>
      [("局外人",some (Slot.mk k none []))] else [[]]
    let copy := if g.names.contains "模仿犯" then [("模仿犯",none)] else []
    if g.cards.length < g.p.slots.length then Family.ofList [] else
      let extras := fun _ : Unit => (Family.ofList outside).prod (other ())
      (Make.assign g.graph g.stock shrink extras).map fun (xs,o,z) =>
        (((g.sorted.map Prod.fst).zip (xs.map some)) ++ o ++ copy,z) := rfl

theorem order : (g.sorted.map Prod.fst).Perm g.cards := by
  simpa [domains,Function.comp_def] using
    (List.mergeSort_perm g.domains (fun a b => a.2.length ≤ b.2.length)).map Prod.fst

def permits : List String → List Slot → Bool
  | [],[] => true
  | a::as,x::xs => g.allowed g.p.y g.p.x a x.front x.back && permits as xs
  | _,_ => false

theorem fits (rs : List (String × List Slot)) (sub : rs ⊆ g.domains)
    (xs : List Slot) (within : xs ⊆ g.stock) :
    Matching.Fits (rs.map Prod.snd) xs ↔ g.permits (rs.map Prod.fst) xs = true := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp [Matching.Fits,permits]
  | cons r rs ih =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.cons_subset.mp sub).1
    cases xs with
    | nil => simp [Matching.Fits,permits]
    | cons x xs =>
      obtain ⟨hx,hs⟩ := List.cons_subset.mp within
      simp [Matching.Fits,permits,hx,ih (List.cons_subset.mp sub).2 xs hs]

def exactTest (xs : List Slot) :=
  decide (xs.Perm g.stock) && g.permits (g.sorted.map Prod.fst) xs

theorem exact_iff (xs : List Slot) :
    g.exactTest xs = true ↔ Matching.Valid g.graph g.stock xs := by
  simp only [exactTest,Bool.and_eq_true,decide_eq_true_eq,Matching.Valid]
  exact and_congr_right fun h => (g.fits g.sorted (List.mergeSort_perm _ _).subset xs h.subset).symm

theorem address (xs : List Slot) (shrink : Bool) :
    g.exactTest xs = true ↔ ∃ i, i < (Matching.assignments g.graph g.stock shrink).size ∧
      (Matching.assignments g.graph g.stock shrink).get i = some xs :=
  (g.exact_iff xs).trans (Matching.assignment_iff _ _ _ _).symm

theorem length_ok {xs : List Slot} (h : g.exactTest xs = true) :
    xs.length = g.cards.length ∧ g.p.slots.length ≤ g.cards.length := by
  have size := ((g.exact_iff xs).mp h).1.length_eq
  simp only [stock,List.length_append,List.length_replicate] at size
  have eq (ns : List String) (ys : List Slot) (ok : g.permits ns ys = true) :
      ys.length = ns.length := by
    induction ns generalizing ys with
    | nil => cases ys <;> simp [permits] at ok ⊢
    | cons n ns ih =>
      cases ys with
      | nil => contradiction
      | cons y ys => exact congrArg Nat.succ (ih ys (Bool.and_eq_true_iff.mp ok).2)
  have k := (eq _ xs (Bool.and_eq_true_iff.mp h).2).trans g.order.length_eq
  omega

def possible := decide (g.p.slots.length ≤ g.cards.length) && !Matching.rejects g.graph g.stock

theorem necessary {xs : List Slot} (h : g.exactTest xs = true) : g.possible = true := by
  simp [possible,(g.length_ok h).2,Matching.keeps [] ((g.exact_iff xs).mp h)]

end Input

/-- 在来源已解出且普通平民来源为空的表示上补齐库存。 -/
def filled (xs : List Slot) := xs.filter (fun x => decide (x ≠ civilian))

theorem padding (xs : List Slot) :
    xs.Perm (filled xs ++ List.replicate (xs.length - (filled xs).length) civilian) := by
  induction xs with
  | nil => simp [filled]
  | cons x xs ih =>
    by_cases e : x = civilian
    · subst x
      have le : (filled xs).length ≤ xs.length := List.length_filter_le _ _
      have h : filled (civilian :: xs) = filled xs := by simp [filled]
      rw [h,List.length_cons,Nat.succ_sub le,List.replicate_succ]
      exact (ih.cons _).trans List.perm_middle.symm
    · have h : filled (x::xs) = x :: filled xs := by simp [filled,e]
      rw [h,List.length_cons,List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append]
      exact ih.cons _

theorem bag_iff (g : Input) (xs : List Slot) (clean : filled g.p.slots = g.p.slots) :
    g.exactTest xs = true ↔ xs.length = g.cards.length ∧
      (filled xs).Perm g.p.slots ∧ g.permits (g.sorted.map Prod.fst) xs = true := by
  constructor
  · intro h
    refine ⟨(g.length_ok h).1,?_,(Bool.and_eq_true_iff.mp h).2⟩
    have k : (filled xs).Perm (filled g.stock) :=
      ((g.exact_iff xs).mp h).1.filter _
    have t (n : Nat) : filled (List.replicate n civilian) = [] := by
      induction n with
      | zero => rfl
      | succ n ih => simp [filled]
    have eq : filled g.stock = g.p.slots := by
      unfold Input.stock filled
      simp only [filled] at t clean
      rw [List.filter_append,t,List.append_nil,clean]
    rwa [eq] at k
  · rintro ⟨len,p,ok⟩
    have h := padding xs
    rw [len,p.length_eq] at h
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.trans (p.append_right _)),ok⟩

namespace Formal
open Rule.Casting

/-- 只读制作名单上的分配。沿用获配表达式的绑定与来源，普通平民不取槽。 -/
def resolved : E :=
  let a := v "分配卡"
  let r := faceOf a
  .bind "槽表" slots (flat "分配卡" roster (.pair cardT slotT)
    (.cond (ordinary a) (.one .seq (a.first.pair (r.pair
      (.cond (neg r common) (source a) (.empty .bag sourceT)))))
      (.empty .seq (.pair cardT slotT))))

def read (r : Row) (k : String) :=
  query schema 0 library ⟨r,[],[],[]⟩ k (.b true)

def values (r : Row) : Result (List (String × Slot)) := do
  let lib := pureDef "普通获配" (.many .seq (.pair cardT slotT)) resolved :: library
  let .many .seq _ vs ← query schema 0 lib ⟨r,[],[],[]⟩ "普通获配" (.b true)
    | throw "普通获配格式"
  vs.mapM fun x => do
    let .pair (.key _ a) s := x | throw "姓名格式"
    return (a,← Make.slot s)

def required {α : Type} (x : Option α) (msg : String) : Result α :=
  match x with
  | some a => .ok a
  | none => .error msg

def load (r : Row) (allow : AllowSlot) : Result (Input × List Slot) := do
  let .key _ m ← required (r.lookup "m") "模组" | throw "模组格式"
  let .key _ y ← required (r.lookup "y") "主线" | throw "主线格式"
  let .many .seq _ vs ← required (r.lookup "x") "副线" | throw "副线格式"
  let key : V → Result String := fun v => match v with
    | .key _ a => .ok a
    | _ => .error "键格式"
  let x ← vs.mapM key
  let b := match r.lookup "extra.b" with
    | some (.just (.n n)) => some n
    | _ => none
  let added := match r.lookup "extra.added" with
    | some (.just (.key _ a)) => some a
    | _ => none
  let p ← Make.loadSlots m {y,x,b,added}
  let .many .seq _ slots ← read r "F2.槽" | throw "槽格式"
  unless (← slots.mapM Make.slot) = p.slots do throw "槽表不一致"
  let .many .seq _ ns ← read r "F1.A" | throw "名单格式"
  let names ← ns.mapM key
  if names.contains "临时工？" then throw "衍生卡"
  let unit := Family.ofList [none]
  let g : Input := ⟨⟨names.map (·,""),unit,unit⟩,p,allow⟩
  let pairs ← values r
  unless pairs.map Prod.fst = g.cards do throw "名单顺序"
  let xs ← g.sorted.mapM fun a => required (pairs.lookup a.1) "缺卡"
  return (g,xs)

theorem parsed {j : Lean.Json} {r : Row} (h : parse j = .ok r) :
    decode j = .ok r ∧ Valid r :=
  ⟨((parse_iff j r).mp h).1,(validate_iff r).mp ((parse_iff j r).mp h).2⟩

end Formal

/-- 整组备选各占一个位置。无证据时保持上界，不把图用于原串排除。 -/
inductive Choice where
  | unknown
  | fixed (g : Input) (xs : Option (List Slot))

def Choice.test : Choice → Bool
  | .unknown => true
  | .fixed g xs =>
    if g.names.contains "临时工？" then true else
      g.possible && (xs.map g.exactTest).getD true

def Choice.gate : Choice → String
  | .unknown => "★"
  | .fixed g xs =>
    if g.names.contains "临时工？" then "★" else if xs.isSome then "定" else "候"

structure Path where
  source : String
  address : List Nat
  raw : String
  choice : Choice

def Path.effective (p : Path) : Choice :=
  if p.source = "U" then .unknown else p.choice

structure Block where
  layer : Nat
  paths : List Path
  external : List (String × List String)

def indices (b : Block) := List.range b.paths.length
def atPath (b : Block) (i : Nat) := (b.paths[i]?.map Path.effective).getD .unknown
def accepted (b : Block) (i : Nat) := (atPath b i).test

def tag (b : Block) (i : Nat) : Atom := ("S",Key.encode ⟨b.layer,i,0,none⟩)
def part (b : Block) (i k : Nat) : Atom :=
  ("C" ++ Key.encode ⟨b.layer,k,0,none⟩,if k = i then (atPath b k).gate else "⊥")

def row (b : Block) (i : Nat) (e : Domain) : Domain :=
  tag b i :: (indices b).map (part b i) ++ e.map ext

def scope (b : Block) :=
  (row b 0 (b.external.map fun x => (x.1,""))).map Prod.fst

theorem keys (b : Block) (i : Nat) {e : Domain} (he : e ∈ product b.external) :
    (row b i e).map Prod.fst = scope b := by
  have x := congrArg (List.map ("E" ++ ·)) (product_keys he)
  simp only [List.map_map,Function.comp_def] at x
  simp only [scope,row,List.map_append,List.map_cons,List.map_map,Function.comp_def,
    part,ext,tag,x]

theorem unique_tag {b : Block} {i k : Nat} {e : Domain}
    (h : tag b i ∈ row b k e) : i = k := by
  simp [row,tag,part,ext] at h
  rcases h with h|⟨a,_,h⟩|⟨a,_,h⟩
  · exact congrArg Key.path (Key.unique h)
  · have bad : 'C' :: _ = ['S'] := congrArg String.data h.1
    simp at bad
  · have bad : 'E' :: a.data = ['S'] := congrArg String.data h
    simp at bad

def rows (b : Block) (ok : Nat → Bool) :=
  ((indices b).filter ok).flatMap fun i => (product b.external).map (row b i)

theorem member {b : Block} {ok : Nat → Bool} {v : Domain} :
    v ∈ rows b ok ↔ ∃ i, i ∈ indices b ∧ ok i = true ∧
      ∃ e ∈ product b.external, row b i e = v := by
  simp [rows,and_assoc]

def relation (b : Block) : Relation := ⟨"制作槽",scope b,rows b (accepted b)⟩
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

/-- 每格对应一个出现号和一个共享赋值。read 才判断该项。 -/
def cells (b : Block) : List BuildScan.Cell :=
  (indices b).flatMap fun i => (List.range (product b.external).length).map fun k =>
    (String.mk (put i (put k [])),false)

def readCell (b : Block) (c : BuildScan.Cell) : Option Domain :=
  let (i,rest) := pop c.1.data
  if accepted b i then (product b.external)[(pop rest).1]?.map (row b i) else none

def plan (b : Block) : BuildScan.Plan := ⟨"制作槽",scope b,cells b,readCell b,"固定槽不合"⟩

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


def prepare (l : Nat) (ps : List Path) (dict : List (String × List String)) : Option Block :=
  let block : Block := ⟨l,ps,dict⟩
  if dict.all (fun p => !p.2.isEmpty) && decide (scope block).Nodup then some block else none

theorem total {l ps dict} (ready : prepare l ps dict = some b)
    (he : e ∈ product b.external) (k : Nat) : ((row b k e).map Prod.fst).Nodup ∧
      b.paths = ps := by
  rw [keys b k he]
  unfold prepare at ready
  dsimp only at ready
  split at ready
  · rename_i h
    cases ready
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).2,rfl⟩
  · contradiction

variable {p : Path} {g : Input} {xs : List Slot}

theorem position (hp : b.paths[i]? = some p) (he : e ∈ product b.external) :
    row b i e ⊆ result b ↔ p.effective.test = true := by
  have hi : i ∈ indices b := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).choose
  rw [stable_row hi he]
  simp [accepted,atPath,hp]

theorem fixed_iff (hp : b.paths[i]? = some p) (he : e ∈ product b.external)
    (hc : p.effective = .fixed g (some xs)) (normal : g.names.contains "临时工？" = false) :
    row b i e ⊆ result b ↔ Matching.Valid g.graph g.stock xs := by
  rw [position hp he,hc,← g.exact_iff]
  simp only [Choice.test,normal,Bool.false_eq_true,↓reduceIte,Option.map_some,
    Option.getD_some,Bool.and_eq_true]
  exact ⟨And.right,fun h => ⟨g.necessary h,h⟩⟩

theorem partial_kept (hp : b.paths[i]? = some p) (he : e ∈ product b.external)
    (hc : p.effective = .fixed g none) (h : Matching.Valid g.graph g.stock xs) :
    row b i e ⊆ result b := by
  rw [position hp he,hc]
  simp [Choice.test,g.necessary ((g.exact_iff xs).mpr h)]

theorem unknown_kept (hp : b.paths[i]? = some p) (he : e ∈ product b.external)
    (hc : p.effective = .unknown) : row b i e ⊆ result b := by
  rw [position hp he,hc]
  rfl

theorem universal (hp : b.paths[i]? = some p) (he : e ∈ product b.external)
    (hu : p.source = "U") : row b i e ⊆ result b :=
  unknown_kept hp he (by simp [Path.effective,hu])

/-- 原串必须独立核验。此处显式列出两个袋之间尚需逐项核对的桥接条件。 -/
def Bridge (g : Input) (xs : List Slot) :=
  filled g.p.slots = g.p.slots ∧ xs.length = g.cards.length ∧
    (filled xs).Perm g.p.slots ∧ g.permits (g.sorted.map Prod.fst) xs = true

def fromRaw (raw : String) (allow : AllowSlot) : Result (Input × List Slot) := do
  let j ← Lean.Json.parse raw
  let r ← Casting.parse j
  let .null _ ← Formal.read r "F2.获配" | throw "获配失败"
  Formal.load r allow

theorem formal_iff (raw : String) (allow : AllowSlot) :
    fromRaw raw allow = .ok (g,xs) ↔
      ∃ j, Lean.Json.parse raw = .ok j ∧ ∃ r, (Casting.decode j = .ok r ∧
        Casting.Valid r) ∧ ∃ t, Formal.read r "F2.获配" = .ok (.null t) ∧
        Formal.load r allow = .ok (g,xs) := by
  simp only [fromRaw,Bind.bind,Except.bind]
  cases a : Lean.Json.parse raw with
  | error => simp
  | ok j =>
    simp only [Except.ok.injEq,exists_eq_left,← Casting.validate_iff,← Casting.parse_iff]
    cases c : Casting.parse j with
    | error =>
      simp [c]
    | ok r =>
      simp only [c,Except.ok.injEq,exists_eq_left]
      cases f : Formal.read r "F2.获配" with
      | error => simp [c,f]
      | ok z => cases z <;> simp [c,f]

theorem formal_pause {allow : AllowSlot} (hp : b.paths[i]? = some p)
    (he : e ∈ product b.external) (hc : p.effective = .fixed g (some xs))
    (read : fromRaw p.raw allow = .ok (g,xs)) (bridge : Bridge g xs) (n x y : Nat) :
    (∃ j r, Lean.Json.parse p.raw = .ok j ∧ Casting.decode j = .ok r ∧ Casting.Valid r) ∧
    (let (d,rs) := generate b n
     row b i e ⊆ (resume rs (pump rs d rs x) y).branch.domain) := by
  obtain ⟨j,a,r,⟨d,v⟩,_⟩ := (formal_iff _ _).mp read
  refine ⟨⟨j,r,a,d,v⟩,?_⟩
  have h := (bag_iff g xs bridge.1).mpr bridge.2
  have hi : i ∈ indices b := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).choose
  apply paused hi he _ n x y
  simp [accepted,atPath,hp,hc,Choice.test,h,g.necessary h]

/-- 原串到局部图的隔离检查。未证明来源次序一致时也只留未知。 -/
def checked (raw : String) (allow : AllowSlot) : Choice :=
  match fromRaw raw allow with
  | .error _ => .unknown
  | .ok (g,xs) =>
    if filled g.p.slots = g.p.slots ∧ xs.length = g.cards.length ∧
        (filled xs).Perm g.p.slots ∧ g.permits (g.sorted.map Prod.fst) xs = true
    then .fixed g (some xs) else .unknown

theorem checked_safe (raw : String) (allow : AllowSlot) :
    (checked raw allow).test = true := by
  unfold checked
  split
  · rfl
  · rename_i g xs _
    split
    · rename_i h
      have ok := (bag_iff g xs h.1).mpr h.2
      simp [Choice.test,ok,g.necessary ok]
    · rfl

end Joint.SlotRelation
