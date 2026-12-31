import Protagonist.CastProof

/-! 直接从生产分支的 get 逆解。混合进位的每一位都来自同一个原地址。 -/
namespace Joint.CastStage
open Lean Rule SlotRelation

variable {s : Seed} {g : Input} {cap i : Nat}

def liftSlots (a : Given) := a.map fun (k,v) => (k,some v)

def legacy (g : Input) : Family (List (String × Option Slot)) :=
  Family.ofList (if g.names.contains "局外人" then g.p.outsiders.map fun k =>
    [("局外人",some (Slot.mk k none []))] else [[]])

theorem outside_eq (g : Input) :
    (legacy g).size = (outside g).size ∧
      ∀ i, (legacy g).get i = ((outside g).get i).map liftSlots := by
  unfold legacy outside
  split
  · simp [Family.ofList,List.getElem?_map,Function.comp_def,liftSlots]
  · refine ⟨rfl,?_⟩
    rintro (_|i) <;> rfl

def axes (s : Seed) (g : Input) (cap : Nat) :=
  (legacy g).prod ((calendar s g).prod (Make.extras s g.roster g.p cap))

def orderAxis (s : Seed) (g : Input) :=
  (Family.permutations (s.calendar.map Prod.fst)).prod (Family.permutations g.names)

def size0 (s : Seed) (g : Input) (cap : Nat) :=
  (Matching.assignments g.graph g.stock true).size * (axes s g cap).size

def width (g : Input) := (Make.labels g.stock g.stock).size

def size1 (s : Seed) (g : Input) (cap : Nat) := size0 s g cap * width g

structure Digits where
  sem : List Slot
  raw : List Slot
  alt : Given
  ds : Make.Calendar
  ex : Json
  dates : List Nat
  ns : List String

def Digits.roles (d : Digits) (g : Input) :=
  (g.sorted.map Prod.fst).zip (d.raw.map some) ++ liftSlots d.alt ++
    (if g.names.contains "模仿犯" then [("模仿犯",none)] else [])

def Digits.json (d : Digits) (s : Seed) (g : Input) : Json :=
  let base := [("m",Json.str s.m),("seats",toJson 4),("talk",toJson s.talk),
      ("special",.str ""),("loops",toJson s.loops),("days",toJson s.days),
      ("title",.str ""),("y",.str g.p.y),("x",toJson g.p.x)] ++
      (s.d.toList.map fun v => ("d",toJson v))
  Json.mkObj (base ++ [("calendar",toJson (Make.calendarJson d.ds d.dates)),
    ("roster",toJson (d.ns.map (Make.cardJson g.roster.board (d.roles g)))),("extra",d.ex)])

def Decoded (s : Seed) (g : Input) (cap i : Nat) (d : Digits) : Prop :=
  let c := Matching.assignments g.graph g.stock true
  let k := i / c.size
  let j := k / (outside g).size
  g.exactTest d.sem = true ∧
  Matching.atIndex true g.graph g.stock (i % c.size) = some d.sem ∧
  (Make.labels g.stock d.sem).get (i / size0 s g cap % width g) = some d.raw ∧
  (outside g).get (k % (outside g).size) = some d.alt ∧
  (calendar s g).get (j % (calendar s g).size) = some d.ds ∧
  (Make.extras s g.roster g.p cap).get
    (j / (calendar s g).size % (Make.extras s g.roster g.p cap).size) = some d.ex ∧
  (orderAxis s g).get (i / size1 s g cap) = some (d.dates,d.ns)

theorem digit {α β : Type} {a : Family α} {b : Family β} {x y k}
    (got : (a.prod b).get (k % (a.size * b.size)) = some (x,y)) :
    a.get (k % a.size) = some x ∧ b.get (k / a.size % b.size) = some y := by
  have h := product_at got
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 1200000 in
theorem decode_address {j : Json}
    (got : (Make.branch s g.roster g.p cap g.allowed).get i = some j) :
    ∃ d, Decoded s g cap i d ∧ d.json s g = j := by
  unfold Make.branch at got
  dsimp only at got
  split at got
  · simp [Family.ofList] at got
  · obtain ⟨⟨⟨rs,ds,ex⟩,dates,ns⟩,grid,rfl⟩ := Option.map_eq_some'.mp got
    obtain ⟨cast,ord,_⟩ := product_at grid
    change (Make.roles g.roster g.p g.allowed true
      (fun _ => (calendar s g).prod (Make.extras s g.roster g.p cap))).get
        (i % (Make.roles g.roster g.p g.allowed true
          (fun _ => (calendar s g).prod (Make.extras s g.roster g.p cap))).size) =
          some (rs,ds,ex) at cast
    rw [g.roles_eq] at cast
    dsimp only at cast
    split at cast
    · simp [Family.ofList] at cast
    · rename_i enough
      obtain ⟨⟨raw,alt,days,extra⟩,atRole,h⟩ := Option.map_eq_some'.mp cast
      cases h
      change (Make.assign g.graph g.stock true (fun _ => axes s g cap)).get
        (i % (Make.assign g.graph g.stock true (fun _ => axes s g cap)).size) =
          some (raw,alt,ds,ex) at atRole
      unfold Make.assign at atRole
      dsimp only at atRole
      split at atRole
      · simp [Family.ofList] at atRole
      · rename_i ne
        obtain ⟨⟨sem,o,days',extra'⟩,low,high,_,_⟩ := weave_at atRole
        obtain ⟨raw',spell,eq⟩ := Option.map_eq_some'.mp high
        cases eq
        change ((Matching.assignments g.graph g.stock true).prod (axes s g cap)).get
          (i % (size0 s g cap * width g) % size0 s g cap) = some (sem,alt,ds,ex) at low
        change (Make.labels g.stock sem).get
          (i % (size0 s g cap * width g) / size0 s g cap) = some raw at spell
        rw [Nat.mod_mul_right_mod] at low
        rw [Nat.mod_mul_right_div_self] at spell
        obtain ⟨cx,ax⟩ := digit low
        obtain ⟨out,cal⟩ := digit ax
        obtain ⟨dy,hExtra⟩ := digit cal
        rw [(outside_eq g).2,(outside_eq g).1] at out
        rw [(outside_eq g).1] at dy hExtra
        obtain ⟨a,ha,rfl⟩ := Option.map_eq_some'.mp out
        have pos : 0 < (Matching.assignments g.graph g.stock true).size := by
          exact Nat.pos_of_ne_zero (by simpa using ne)
        have m := matching_at (Nat.mod_lt _ pos) cx
        refine ⟨⟨sem,raw,a,ds,ex,dates,ns⟩,⟨(g.exact_iff _).mpr m.1,m.2,
          spell,ha,dy,hExtra,?_⟩,rfl⟩
        have sz : (Make.roles g.roster g.p g.allowed true
            (fun _ => (calendar s g).prod (Make.extras s g.roster g.p cap))).size =
            size1 s g cap := by
          rw [g.roles_eq]
          dsimp only
          rw [if_neg enough]
          unfold Make.assign
          dsimp only
          rw [if_neg ne]
          rfl
        rw [← sz]
        exact ord

def Digits.ordered (d : Digits) := byDate d.ds d.dates

def Digits.given (d : Digits) (g : Input) := named g.sorted d.raw ++ d.alt

structure ObservationSupport (g : Input) (d : Digits) (observe : Observe) : Prop where
  blank : observe g.p g.names [] none none = true
  alt : observe g.p g.names d.alt none none = true
  dates : observe g.p g.names d.alt (some d.ordered) none = true
  more : ∀ u : Given, u ⊆ d.alt ++ named g.sorted d.sem →
    observe g.p g.names u (some d.ordered) (some d.ex) = true

open SlotValid Casting

def Present (r : Row) (a : V) :=
  ∀ z, eval deps (view r) unitRow slots = .ok z →
    ∃ ty xs, eval deps (view r) (("槽表",z)::unitRow) baseCards =
        .ok (.many .seq ty xs) ∧ a ∈ xs

structure CastSupport (s : Seed) (g : Input) (d : Digits) (r : Row) : Prop where
  valid : Valid r
  header : PartialRead.Extends (view (known s g.p)) (view r)
  dates : PartialRead.Extends (view (dated s g d.ordered)) (view r)
  full : PartialRead.Extends (view (fixed s g (d.given g) d.ns d.ordered d.ex)) (view r)
  each : ∀ p ∈ d.given g, Present r (card g [p] p.1)

theorem size_eq (s : Seed) (g : Input) (cap : Nat) :
    size0 s g cap = (Matching.assignments g.graph g.stock true).size *
      ((outside g).size * ((calendar s g).size * (Make.extras s g.roster g.p cap).size)) := by
  rw [← (outside_eq g).1]
  rfl

set_option maxHeartbeats 1400000 in
theorem keep_decoded {d : Digits} {r : Row} {observe : Observe} {first : Row → Bool}
    (dec : Decoded s g cap i d) (read : ObservationSupport g d observe)
    (header : first (dated s g d.ordered) = true)
    (sup : CastSupport s g d r) : keep s cap observe first g i = true := by
  obtain ⟨hx,m,spell,out,days,extra,ord⟩ := dec
  have init := read_kept sup.header sup.valid
  have enough := g.necessary hx
  have dayTest := calendar_kept sup.valid sup.dates
  have complete := read_kept sup.full sup.valid
  have seen := read.more d.alt (List.subset_append_left ..)
  have one : ∀ p ∈ d.given g,
      localTest (dated s g d.ordered) (card g [p] p.1) = true :=
    fun p hp => local_kept sup.valid sup.dates (sup.each p hp)
  have head : headOK g (localTest (dated s g d.ordered)) d.alt = true := by
    cases e : d.alt with
    | nil => rfl
    | cons x xs =>
      exact one x (List.mem_append_right _ (by simp [e]))
  have step := path_kept (rows := g.sorted) (basis := g.stock)
    (one := fun a v => localTest (dated s g d.ordered) (card g [(a,v)] a))
    (observe := fun u => observe g.p g.names u (some d.ordered) (some d.ex))
    ((g.exact_iff _).mp hx) m spell read.more
    (fun p hp => one p (List.mem_append_left _ hp))
  simp only [size1,size_eq,width,orderAxis] at ord step
  simp only [Digits.ordered,Digits.given] at header head dayTest complete seen step
  have dates := read.dates
  unfold Digits.ordered at dates
  simp [keep,init,enough,read.blank,read.alt,out,days,ord,header,dayTest,dates,extra,head,seen,step,complete,Id.run]

theorem keep_original {j : Json} {observe : Observe} {first : Row → Bool}
    (got : (Make.branch s g.roster g.p cap g.allowed).get i = some j)
    (support : ∀ d, Decoded s g cap i d → d.json s g = j →
      ObservationSupport g d observe ∧ first (dated s g d.ordered) = true ∧ ∃ r, CastSupport s g d r) :
    keep s cap observe first g i = true := by
  obtain ⟨d,h,eq⟩ := decode_address got
  obtain ⟨read,header,r,localOk⟩ := support d h eq
  exact keep_decoded h read header localOk

end Joint.CastStage
