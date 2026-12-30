import Protagonist.SlotValues

namespace Joint.SlotSupport
open Rule SlotRelation SlotBridge Support

variable {w : String} {j : Lean.Json} {r : Row}

/-- 获配及加载均从同一合法行取得，许可函数可以任意。 -/
theorem raw (parse : Lean.Json.parse w = .ok j) (dec : Casting.decode j = .ok r)
    (valid : Casting.Valid r) (allow : AllowSlot) :
    ∃ g xs, Formal.load r allow = .ok (g,xs) ∧ fromRaw w allow = .ok (g,xs) := by
  obtain ⟨g,xs,h⟩ := SlotValues.load valid allow
  exact ⟨g,xs,h,(formal_iff _ _).mpr ⟨j,parse,r,⟨dec,valid⟩,_,(SlotValid.reads valid).2,h⟩⟩

def Supported (w : String) (allow : AllowSlot) : Prop :=
  ∃ g xs, fromRaw w allow = .ok (g,xs) ∧ checked w allow = .fixed g (some xs) ∧
    g.exactTest xs = true ∧ g.possible = true ∧
    (∀ shrink, ∃ k, k < (Matching.assignments g.graph g.stock shrink).size ∧
      (Matching.assignments g.graph g.stock shrink).get k = some xs) ∧
    ∀ (b : Block) (i : Nat) (p : Path) (e : Domain), b.paths[i]? = some p →
      p.raw = w → p.effective = checked w allow → e ∈ ObservationLayer.product b.external →
      ∀ n x y : Nat, let (d,rs) := SlotRelation.generate b n;
                      row b i e ⊆ (resume rs (pump rs d rs x) y).branch.domain

theorem allSlots (parse : Lean.Json.parse w = .ok j) (dec : Casting.decode j = .ok r)
    (valid : Casting.Valid r) : Supported w allowAll := by
  obtain ⟨g,xs,h,read⟩ := raw parse dec valid allowAll
  obtain ⟨fixed,ok⟩ := SlotRows.acceptedRaw read
  refine ⟨g,xs,read,fixed,ok,g.necessary ok,fun s => (g.address xs s).mp ok,?_⟩
  intro b i p e hp hw hc he n x y
  subst w
  exact (formal_pause hp he (hc.trans fixed) read (SlotRows.loaded valid h) n x y).2

theorem noGains (parse : Lean.Json.parse w = .ok j) (dec : Casting.decode j = .ok r)
    (valid : Casting.Valid r) (q : Query) (empty : (gainsOf q).isEmpty = true) :
    Supported w (restrictSlots q) := by
  rw [unrestricted q empty]
  exact allSlots parse dec valid

variable {g : Input} {xs : List Slot} {allow : AllowSlot}

/-- 从实际加载抽取原序配对及排序后的按名读取，不要求允许任何边。 -/
theorem dataOf (h : Formal.load r allow = .ok (g,xs)) :
    g.allowed = allow ∧ ∃ ps, Formal.values r = .ok ps ∧
      ps.map Prod.fst = g.cards ∧
      g.sorted.mapM (fun a => fetch ps a.1) = .ok xs ∧
      ∃ t vs, Formal.read r "F2.槽" = .ok (.many .seq t vs) ∧
        vs.mapM Make.slot = .ok g.p.slots := by
  unfold Formal.load at h
  repeat' first
    | rw [bindOK] at h; obtain ⟨_,_,h⟩ := h
    | split at h
    | contradiction
  cases h
  subst_vars
  exact ⟨rfl,_,by assumption,by assumption,by assumption,_,_,by assumption,by assumption⟩

def Permitted (g : Input) (ps : List (String × Slot)) :=
  ∀ z ∈ ps, g.allowed g.p.y g.p.x z.1 z.2.front z.2.back = true

theorem permitsPairs (g : Input) (ps : List (String × Slot)) :
    g.permits (ps.map Prod.fst) (ps.map Prod.snd) = true ↔ Permitted g ps := by
  induction ps with
  | nil => simp [Input.permits,Permitted]
  | cons z ps ih => simp [Input.permits,ih,Permitted]

/-- 用同一姓名查回完整槽，不能分别置换两列。 -/
theorem paired {ps : List (String × Slot)}
    (nd : g.cards.Nodup) (names : ps.map Prod.fst = g.cards)
    (read : g.sorted.mapM (fun a => fetch ps a.1) = .ok xs) :
    ∃ qs : List (String × Slot), qs.Perm ps ∧ qs.map Prod.fst = g.sorted.map Prod.fst ∧
      qs.map Prod.snd = xs := by
  let pair := fun a => (a,value ps a)
  have p := g.order.map pair
  rw [← names] at p nd
  have back : (ps.map Prod.fst).map pair = ps := by
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id ps)
    apply List.map_congr_left
    rintro ⟨a,s⟩ m
    simp [pair,value,fetch,lookup_mem nd m,Formal.required,Except.toOption]
  rw [back] at p
  refine ⟨_,p,?_,?_⟩
  · simp [List.map_map,pair,Function.comp_def]
  · rw [mapped read,List.map_map,List.map_map]
    rfl



/-- 用全允加载取得原行比较证据，受限图仍独立从同一行读取槽表。 -/
theorem criterion (valid : Casting.Valid r) (load : Formal.load r allow = .ok (g,xs))
    {ps : List (String × Slot)} (values : Formal.values r = .ok ps) :
    g.allowed = allow ∧ ps.map Prod.fst = g.cards ∧
    (filled xs).Perm g.p.slots ∧
    (g.exactTest xs = true ↔ Permitted g ps) := by
  obtain ⟨a,_,v,n,f,_,_,s,d⟩ := dataOf load
  rw [values] at v
  cases v
  obtain ⟨_,_,ha⟩ := SlotValues.load valid allowAll
  obtain ⟨_,_,_,w,z,_,u,eq⟩ := SlotRows.evidence valid ha
  rw [values] at w
  cases w
  rw [s] at z
  cases z
  obtain ⟨qs,p,nq,sq⟩ := paired (distinct_cards (SlotValid.distinct valid load)) n f
  have bag : (filled xs).Perm g.p.slots := by
    rw [← sq]
    exact ((p.map Prod.snd).filter _).trans (compared eq u d)
  have clean : filled g.p.slots = g.p.slots :=
    List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp (bag.symm.subset h)).2
  have len : xs.length = g.cards.length := by
    rw [← sq,← n,List.length_map,List.length_map]
    exact p.length_eq
  refine ⟨a,n,bag,?_⟩
  rw [bag_iff g xs clean,and_iff_right len,and_iff_right bag,← nq,← sq,permitsPairs]
  exact ⟨fun h z hz => h z (p.symm.subset hz),fun h z hz => h z (p.subset hz)⟩

/-- 准确定位尚需历史证据的条件。背面与来源不参与此许可函数。 -/
theorem master_iff (q : Query) (valid : Casting.Valid r)
    (load : Formal.load r (restrictSlots q) = .ok (g,xs))
    {ps : List (String × Slot)} (values : Formal.values r = .ok ps) :
    g.exactTest xs = true ↔
      (gainsOf q).isEmpty = false → g.p.y = "FS.R3" → g.p.x = ["FS.R6"] →
      ∀ z ∈ ps, z.2.front = master → (master,z.1) ∈ (inference q).domain := by
  obtain ⟨a,_,_,iff⟩ := criterion valid load values
  rw [iff,Permitted,a]
  constructor
  · intro h gains y x z m front
    have ok := h z m
    rw [y,x,front,restricted q gains] at ok
    simpa using ok
  · intro h z m
    by_cases gains : (gainsOf q).isEmpty = false
    · by_cases y : g.p.y = "FS.R3"
      · by_cases x : g.p.x = ["FS.R6"]
        · by_cases front : z.2.front = master
          · rw [y,x,front,restricted q gains]
            simpa using h gains y x z m front
          · simp [restrictSlots,gains,front]
        · simp [restrictSlots,gains,x]
      · simp [restrictSlots,gains,y]
    · simp at gains
      rw [unrestricted q (by simp [gains])]
      rfl


theorem original (parse : Lean.Json.parse w = .ok j) (dec : Casting.decode j = .ok r)
    (valid : Casting.Valid r) (allow : AllowSlot) :
    ∃ g xs ps, fromRaw w allow = .ok (g,xs) ∧ Formal.load r allow = .ok (g,xs) ∧
      Formal.values r = .ok ps ∧ ps.map Prod.fst = g.cards ∧
      (∃ qs : List (String × Slot), qs.Perm ps ∧ qs.map Prod.fst = g.sorted.map Prod.fst ∧
        qs.map Prod.snd = xs) ∧ (filled xs).Perm g.p.slots ∧
      (g.exactTest xs = true ↔ ∀ z ∈ ps, allow g.p.y g.p.x z.1 z.2.front z.2.back = true) := by
  obtain ⟨g,xs,h,read⟩ := raw parse dec valid allow
  obtain ⟨a,ps,v,n,f,_⟩ := dataOf h
  obtain ⟨_,_,bag,ok⟩ := criterion valid h v
  rw [Permitted,a] at ok
  exact ⟨g,xs,ps,read,h,v,n,paired (distinct_cards (SlotValid.distinct valid h)) n f,bag,ok⟩

end Joint.SlotSupport
