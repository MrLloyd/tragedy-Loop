import Proof.Domain
namespace Forward
namespace Joint

def fits (dest : String → String) (x : Part) : Prop :=
  ∀ m ∈ x.moves, m.dest = dest m.card

def feasible (dest : String → String) (xs : List Part) : Prop :=
  xs = [] ∨ ∃ x ∈ xs, fits dest x

theorem pick {dest : String → String} {xs : List Part} (h : feasible dest xs) :
    ∃ x ∈ (if xs.isEmpty then [default] else xs), fits dest x := by
  cases xs with
  | nil => exact ⟨default,by simp,by simp [fits,default]⟩
  | cons => simpa [feasible] using h

theorem ready (name : String) (parts : List (List Part)) (run : List Part → Change)
    (dest : String → String) (h : ∀ xs ∈ parts, feasible dest xs) :
    ∃ i, joint name parts run = .ok i := by
  have selections : ∃ ys ∈ products (parts.map fun xs => if xs.isEmpty then [default] else xs),
      ∀ y ∈ ys, fits dest y := by
    induction parts with
    | nil => exact ⟨[],by simp [products]⟩
    | cons xs xss ih =>
      obtain ⟨x,mem,valid⟩ := pick (h xs (by simp))
      obtain ⟨ys,sub,all⟩ := ih (fun a m => h a (List.mem_cons_of_mem _ m))
      exact ⟨x :: ys, List.mem_flatMap.mpr ⟨x,mem,List.mem_map.mpr ⟨ys,sub,rfl⟩⟩,by simp only [List.forall_mem_cons]; exact ⟨valid,all⟩⟩
  obtain ⟨ys,sub,all⟩ := selections
  have agree (m : Move) (hm : m ∈ ys.flatMap Part.moves) : m.dest = dest m.card := by
    obtain ⟨x,hx,inX⟩ := List.mem_flatMap.mp hm
    exact all x hx m inX
  have ok : compatible (ys.flatMap Part.moves) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    by_cases same : a.card = b.card
    · simp [agree a ha,agree b hb,same]
    · simp [same]
  obtain ⟨x,xs,eq⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem ((List.mem_filter (p := fun vs : List Part => compatible (vs.flatMap Part.moves))).mpr ⟨sub,ok⟩))
  simp only [joint,eq,Pure.pure,Except.pure]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem still (dst : String → String) (xs : List Part) (h : ∀ x ∈ xs, x.moves = []) :
    feasible dst xs := by
  by_cases empty : xs = []
  · exact .inl empty
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ empty
  exact .inr ⟨x,m,by simp [fits,h x m]⟩

theorem common (z t : String) : ∃ d ∈ boards, d ≠ z ∧ d ≠ t := by
  by_cases a : "医院" = z <;> by_cases b : "神社" = z <;>
    by_cases u : "医院" = t <;> by_cases v : "神社" = t <;>
    first | exact ⟨"医院",by simp [boards],a,u⟩ | exact ⟨"神社",by simp [boards],b,v⟩ |
      exact ⟨"都市",by simp [boards],by subst_vars; decide,by subst_vars; decide⟩ |
      subst_vars; contradiction

theorem eventFits (c : Config) (p : Core) (code mode a virtual prev : String) (seg : Segment)
    (d : String) (hd : d ∈ boards) (hne : d ≠ eventArea c p.board a virtual) :
    feasible (fun _ => d) (eventPart c p code mode a virtual prev seg) := by
  cases seg <;> simp only [eventPart,Id.run,pure,Pure.pure]
  all_goals try
    apply still
    try simp only [options,List.forall_mem_map,List.forall_mem_flatMap,reveal]
    try simp
    done
  case «自移» =>
    refine .inr ⟨_,List.mem_map_of_mem hd,?_⟩
    simp [fits]
  case «可疑信件» =>
    by_cases em : nearAt p.board a (eventArea c p.board a virtual) = []
    · exact .inl (by simp [em])
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ em
    exact .inr ⟨_,List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hd⟩,by simp [fits]⟩
  case «孤守» =>
    split
    · exact .inl rfl
    · let xs := (nearAt p.board a (eventArea c p.board a virtual)).erase a
      have ok : List.replicate xs.length d ∈ guesses (boards.erase (eventArea c p.board a virtual)) xs.length := by
        rw [guesses_iff]
        have m := (List.mem_erase_of_ne hne).mpr hd
        simp [List.mem_replicate,m]
      refine .inr ⟨_,List.mem_map_of_mem ok,?_⟩
      simp only [fits,List.forall_mem_map]
      intro x hx
      exact (List.mem_replicate.mp (List.of_mem_zip hx).2).2
  all_goals try split <;> apply still <;> simp [options,reveal]

end Joint

theorem effect_ready (c : Config) (p : Core) (n : Nat) (plan : EffectPlan) :
    ∃ i, effectInstruction c p n plan = .ok i := by
  rcases plan with ⟨code,mode,v,a,b,prev,prev2,pair,rest⟩
  obtain ⟨d,hd,ha,hb⟩ := Joint.common (eventArea c p.board a v) (eventArea c p.board b v)
  have ok (xs : List Part) (hx : Joint.feasible (fun _ => d) xs)
      (ys : List Part) (hy : Joint.feasible (fun _ => d) ys) (k : List Part → Change) :
      ∃ i, joint "事件参数" [xs,ys] k = .ok i :=
    Joint.ready _ _ _ (fun _ => d) (by simp [hx,hy])
  simp only [effectInstruction,Pure.pure,Except.pure]
  have right (y : Segment) : Joint.feasible (fun _ => d)
      (if b == "" then [] else eventPart c p code mode b v prev2 y) := by
    split
    · exact .inl rfl
    · exact Joint.eventFits _ _ _ _ _ _ _ _ d hd hb
  have both := ok _ (Joint.eventFits c p code mode a v prev pair.left d hd ha) _
    (right (pair.right.getD pair.left))
  split
  · by_cases empty : (b == "") = true
    · simp only [empty,if_true] at both ⊢
      split <;> first | exact ⟨_,rfl⟩ | apply both
    · simp only [if_neg empty] at both ⊢
      split <;> first | exact ⟨_,rfl⟩ | apply both
  · apply both

theorem incident_ready (s : State) (p : Core) (v : s.config.Valid) (op : EventOp) :
    ∃ i, incidentInstruction s p op = .ok i := by
  cases op with
  | event => exact event_ready s p v
  | effect plan => exact effect_ready _ _ _ _
  | _ => exact ⟨_,rfl⟩

theorem reachable_incident_progress {c : Config} {s : State} (h : Reach c s)
    (pc : s.now.pc = .active) (op : EventOp) (fs : List Frame)
    (stack : s.now.stack = .run (.incident op) :: fs) :
    ∃ l t, step s l = .ok t := by
  obtain ⟨eq,valid,_⟩ := reachable_history h
  obtain ⟨i,ok⟩ := incident_ready s {s.now with stack := fs} (eq.symm ▸ valid) op
  apply generated_progress s i.instruction _ i.openDomain
  simp only [instruction,pc]
  simp only [roundInstruction,stack,ok,Except.map]

end Forward
