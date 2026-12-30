import Protagonist.Propagation

/-! 固定原地址的一条具体路径。表只在该路径内使用，不按观察合并路径。 -/
namespace Joint.ObservationRelation
open Rule Machine Support

/-- 层号与路径出现号由固定层分配。组游标共用，消息游标按授权列号区分。 -/
structure Key where
  layer : Nat
  path : Nat
  cut : Nat
  column : Option Nat
  deriving DecidableEq

-- 内部地址的自定界下标，只有表内位置，不编码游戏文本。
def put (n : Nat) (tail : List Char) := List.replicate n '1' ++ '0' :: tail

def pop : List Char → Nat × List Char
  | '1' :: xs => let p := pop xs; (p.1 + 1,p.2)
  | _ :: xs => (0,xs)
  | [] => (0,[])

theorem pop_put (n : Nat) (xs : List Char) : pop (put n xs) = (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pop ('1' :: put n xs) = _
    simp [pop,ih]

def Key.encode (k : Key) : String :=
  String.mk (put k.layer (put k.path (put k.cut (match k.column with
    | none => []
    | some i => put i []))))

def Key.decode (s : String) : Key :=
  let (l,x) := pop s.data
  let (p,y) := pop x
  let (c,z) := pop y
  ⟨l,p,c,if z.isEmpty then none else some (pop z).1⟩

theorem Key.restore (k : Key) : decode k.encode = k := by
  rcases k with ⟨l,p,c,_|i⟩
  · simp [decode,encode,pop_put]
  · have ne : (put i []).isEmpty = false := by simp [put]
    simp [decode,encode,pop_put,ne]

theorem Key.unique {a b : Key} (h : a.encode = b.encode) : a = b := by
  simpa [restore] using congrArg decode h

def atCut (s : State) (i : Nat) := {s with log := s.log.take i}

/-- 从同一个整步取所有列。比较目标前段，停点额外要求没有剩余。 -/
def aligned {α : Type} [DecidableEq α] (stop : Bool) (got goal : List α) :=
  decide (got = goal.take got.length) && (!stop || got.length == goal.length)

theorem aligned_prefix {α : Type} [DecidableEq α] (a b : List α) :
    aligned false a b = decide (a <+: b) := by simp [aligned,List.prefix_iff_eq_take]

theorem aligned_stop {α : Type} [DecidableEq α] (a b : List α) :
    aligned true a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [aligned]
  exact ⟨fun h => (List.prefix_iff_eq_take.mpr h.1).eq_of_length h.2,
    fun h => by subst b; simp⟩

def check (h : Target) (s : State) (stop : Bool) :=
  let gs := groupsOf h s
  h.zipIdx.all fun (v,k) =>
    aligned stop (visible s v.seat) v.msgs && aligned stop (groupColumn gs k) v.counts

theorem check_eq (h : Target) (s : State) (stop : Bool) :
    check h s stop = if stop then exactView h s else fits h s := by
  cases stop <;> simp [check,aligned_prefix,aligned_stop,exactView,fits]

theorem prefix_of_log {h : Target} {s t : State} (sub : s.log <+: t.log)
    (ok : fits h t = true) : fits h s = true := by
  obtain ⟨tail,e⟩ := sub
  apply List.all_eq_true.mpr
  rintro ⟨v,k⟩ hv
  have last := of_decide_eq_true (List.all_eq_true.mp ok (v,k) hv)
  apply decide_eq_true
  simp only [visible,groupColumn,groupsOf,Protocol.choiceGroups,← e,
    List.flatMap_append,List.filterMap_append,List.map_append] at last
  exact ⟨(List.prefix_append ..).trans last.1,(List.prefix_append ..).trans last.2⟩

/-- 成功步的两种增量来自同一事件，包括空消息及全零组。 -/
theorem delta {s t : State} {l : Label} (edge : step Round.program s l = .ok t)
    (h : Target) :
    ∃ e : Event, t.log = s.log ++ [e] ∧
      (∀ i, visible t i = visible s i ++ (project i e.messages).map canon) ∧
      groupsOf h t = groupsOf h s ++ Protocol.choiceGroups (h.map View.seat) [e] := by
  obtain ⟨ms,log,_⟩ := Space.Safety.exact_event edge
  refine ⟨_,log,?_,?_⟩
  · intro i
    simp [visible,log]
  · simp only [groupsOf,Protocol.choiceGroups,log,List.filterMap_append]

def cuts (s : State) := List.range (s.log.length + 1)

def tests (h : Target) (s : State) (stop : Bool) :=
  check h s stop :: (cuts s).map fun i => check h (atCut s i) false

theorem tests_eq (h : Target) (s : State) (stop : Bool) :
    (∀ b ∈ tests h s stop, b = true) ↔ (if stop then exactView h s else fits h s) = true := by
  rw [← check_eq]
  constructor
  · exact fun all => all _ (List.mem_cons_self ..)
  intro ok b hb
  rcases List.mem_cons.mp hb with rfl|mem
  · exact ok
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rw [check_eq] at ok ⊢
  apply prefix_of_log (List.take_prefix i s.log)
  cases stop
  · exact ok
  · exact fits_of_replay (ls := []) (s := s) rfl ok

structure Address where
  layer : Nat
  path : Nat

def cell (a : Address) (i : Nat) (k : Option Nat) (n : Nat) : Atom :=
  (Key.encode ⟨a.layer,a.path,i,k⟩, toString n)

def cursors (a : Address) (h : Target) (s : State) : Domain :=
  (cuts s).flatMap fun i =>
    let t := atCut s i
    cell a i none (groupsOf h t).length ::
      h.zipIdx.map fun (v,k) => cell a i (some k) (visible t v.seat).length

-- 门位以非数字开头，与游标地址分离。仅此路径的私有坐标可填缺位。
def gate (a : Address) := "O" ++ (Key.mk a.layer a.path 0 none).encode

def live (a : Address) (d : Domain) : Domain := (gate a,"开") :: d
def spare (a : Address) (d : Domain) (tag : String) : Domain :=
  (gate a,tag) :: d.map fun x => (x.1,tag)

def reserve (a : Address) (d : Domain) := [spare a d "★",spare a d "⊥"]

def table (a : Address) (d : Domain) (b : Bool) : Relation :=
  ⟨"O", (live a d).map Prod.fst,
    if b then live a d :: reserve a d else reserve a d⟩

def seed (a : Address) (d : Domain) : Branch :=
  ⟨live a d ++ (reserve a d).flatten,[]⟩

theorem table_scoped (a : Address) (d : Domain) (b : Bool) : Scoped (table a d b) := by
  intro row hr x hx
  have eq : row.map Prod.fst = (table a d b).vars := by
    cases b <;> simp [table,reserve] at hr
    · rcases hr with rfl|rfl <;> simp [spare,table,live,List.map_map,Function.comp_def]
    · rcases hr with rfl|rfl|rfl <;> simp [spare,table,live,List.map_map,Function.comp_def]
  rw [← eq]
  exact List.mem_map_of_mem hx

theorem row_model {r : Relation} {v : Domain} (mem : v ∈ r.rows) : Models v r :=
  fun _ hx _ => ⟨v,mem,hx,List.Subset.refl _⟩

theorem required {a : Address} {d v : Domain} {b : Bool}
    (m : Models v (table a d b)) (sub : live a d ⊆ v) : b = true := by
  obtain ⟨row,hr,hx,_⟩ := m (gate a,"开") (sub (List.mem_cons_self ..))
    (by simp [table,live])
  cases b
  · simp [table,reserve] at hr
    rcases hr with rfl|rfl <;> simp [spare] at hx
  · rfl

theorem models_iff (a : Address) (d : Domain) (b : Bool) :
    Models (live a d) (table a d b) ↔ b = true := by
  refine ⟨fun m => required m (List.Subset.refl _),?_⟩
  rintro rfl
  exact row_model (by simp [table])

def networkO (a : Address) (d : Domain) (bs : List Bool) := bs.map (table a d)

def stable (a : Address) (d : Domain) (bs : List Bool) :=
  (propagate (networkO a d bs) (seed a d)).domain

theorem reserve_safe (a : Address) (d : Domain) (bs : List Bool)
    {v : Domain} (hv : v ∈ reserve a d) : v ⊆ stable a d bs := by
  apply (propagate_iff _ (seed a d)).mpr
  · intro x hx
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨v,hv,hx⟩)
  · intro r hr
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
    apply row_model
    cases b <;> simp [table,hv]

theorem stable_iff (a : Address) (d : Domain) (bs : List Bool) :
    live a d ⊆ stable a d bs ↔ ∀ b ∈ bs, b = true := by
  constructor
  · intro sub b hb
    have sc : ∀ r ∈ networkO a d bs, Scoped r := by
      intro r hr
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
      exact table_scoped a d u
    exact required (propagate_stable _ sc (seed a d) _ (List.mem_map_of_mem hb)) sub
  · intro ok
    have mod : ∀ r ∈ networkO a d bs, Models (live a d) r := by
      intro r hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
      exact (models_iff ..).mpr (ok b hb)
    exact (propagate_iff mod (seed a d)).mpr fun _ hx => List.mem_append_left _ hx

def survives (a : Address) (h : Target) (s : State) (bs : List Bool) : Prop :=
  let d := cursors a h s
  live a d ⊆ stable a d bs

theorem at_point (a : Address) (h : Target) (s : State) (stop : Bool) :
    survives a h s (tests h s stop) ↔
      (if stop then exactView h s else fits h s) = true :=
  (stable_iff ..).trans (tests_eq ..)

theorem edge_iff (a : Address) (h : Target) {s t : State} {l : Label}
    (edge : step Round.program s l = .ok t) :
    survives a h s (tests h s false) ∧ survives a h t (tests h t false) ↔
      fits h t = true := by
  obtain ⟨e,log,_⟩ := delta edge h
  rw [at_point,at_point]
  exact ⟨And.right,fun ht => ⟨prefix_of_log ⟨[e],log.symm⟩ ht,ht⟩⟩

/-- 初见只能从合法初始化取。旧前缀仍用原根的初见。 -/
def historyTests (q : Query) (j : Lean.Json) (root t : State) :=
  q.agrees j root :: tests q.target t true

theorem history_iff (a : Address) (q : Query) (j : Lean.Json) (root t : State) :
    survives a q.target t (historyTests q j root t) ↔
      q.agrees j root = true ∧ exactView q.target t = true := by
  unfold survives historyTests
  rw [stable_iff,List.forall_mem_cons,tests_eq]
  simp

theorem original_iff (a : Address) (q : Query) (w : String) (ls : List Label) :
    (∃ j root t, Lean.Json.parse w = .ok j ∧
      Flow.beginGame Round.program Round.extra j = .ok root ∧
      replay Round.program root ls = .ok t ∧
      survives a q.target t (historyTests q j root t)) ↔
    (∃ j root t, Lean.Json.parse w = .ok j ∧
      (Flow.beginGame Round.program Round.extra j = .ok root ∧ q.agrees j root = true) ∧
      replay Round.program root ls = .ok t ∧ exactView q.target t = true) := by
  simp only [history_iff,and_assoc]
  exact ⟨fun ⟨j,s,t,p,i,r,h,e⟩ => ⟨j,s,t,p,i,h,r,e⟩,
    fun ⟨j,s,t,p,i,h,r,e⟩ => ⟨j,s,t,p,i,r,h,e⟩⟩

theorem next_slice {α : Type} {xs ys goal : List α} (old : xs <+: goal) :
    xs ++ ys <+: goal ↔ ys <+: goal.drop xs.length := by
  obtain ⟨rest,rfl⟩ := old
  rw [List.drop_left,List.prefix_append_right_inj]

/-- 每席按旧消息游标、同一旧组游标对齐。一次跨越多条消息也没有中间停点。 -/
theorem slices_iff {s t : State} {l : Label} {h : Target}
    (edge : step Round.program s l = .ok t) (old : fits h s = true) :
    ∃ e : Event, t.log = s.log ++ [e] ∧
      (fits h t = true ↔ ∀ p ∈ h.zipIdx,
        (project p.1.seat e.messages).map canon <+:
          p.1.msgs.drop (visible s p.1.seat).length ∧
        groupColumn (Protocol.choiceGroups (h.map View.seat) [e]) p.2 <+:
          p.1.counts.drop (groupsOf h s).length) := by
  obtain ⟨e,log,msg,grp⟩ := delta edge h
  refine ⟨e,log,?_⟩
  unfold fits at old ⊢
  simp only [List.all_eq_true,decide_eq_true_eq] at old ⊢
  apply forall_congr'
  rintro ⟨v,k⟩
  apply forall_congr'
  intro hv
  have prev := old (v,k) hv
  simp only [msg,grp,groupColumn,List.map_append] at prev ⊢
  rw [next_slice prev.1,next_slice prev.2,List.length_map]

theorem history_models (a : Address) (q : Query) (j : Lean.Json) (root t : State) :
    (∀ r ∈ networkO a (cursors a q.target t) (historyTests q j root t),
      Models (live a (cursors a q.target t)) r) ↔
      q.agrees j root = true ∧ exactView q.target t = true := by
  rw [← history_iff a]
  unfold survives
  simp only [networkO,List.forall_mem_map,models_iff,stable_iff]

theorem history_pause (a : Address) (q : Query) (j : Lean.Json) (root t : State)
    (first : q.agrees j root = true) (hit : exactView q.target t = true) (fuel : Nat) :
    let d := cursors a q.target t
    let rs := networkO a d (historyTests q j root t)
    live a d ⊆ (pump rs (seed a d) rs fuel).branch.domain := by
  intro d rs
  apply pump_safe ((history_models a q j root t).mpr ⟨first,hit⟩) _ (List.Subset.refl _)
  exact fun _ hx => List.mem_append_left _ hx

/-- 缺证时不施加该项约束。其余项仍须全部满足，未知本身不能证明命中。 -/
def upper (bs : List (Option Bool)) := bs.map (·.getD true)

theorem upper_iff (a : Address) (d : Domain) (bs : List (Option Bool)) :
    live a d ⊆ stable a d (upper bs) ↔ some false ∉ bs := by
  rw [stable_iff]
  constructor
  · intro all bad
    have no := all _ (List.mem_map_of_mem (f := fun x : Option Bool => x.getD true) bad)
    contradiction
  · intro ok b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    cases x with
    | none => rfl
    | some b => cases b with
      | false => exact (ok hx).elim
      | true => rfl

end Joint.ObservationRelation
