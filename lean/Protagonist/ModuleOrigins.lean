import Protagonist.ModuleForget

/-! 每条来源坐标从当版实收读点取得整列候选。相同来源名严格复用同一个
    列内位置。表内未选候选的身份轴也要有值，不以选中的一项代替整列。 -/
namespace Joint.ModuleSupport.Origins

def Selected (ts : List Test) : Prop := ∃ t ∈ ts, t.holds "0" = true

def deaths (p : Scope) (e : Section) : List Test :=
  (e.body.filter fun r => r.hasDeath || r.spent).flatMap fun r =>
    (r.post.dead.filter (!r.prior.dead.contains ·)).map fun a =>
      p.atRole r.prior a (deathKey p r.prior)

def hope (p : Scope) (s : Section) : List Test :=
  let b := s.start.post
  let old := s.start.prior
  let high := (b.living.filter fun a => 1 < b.cycle && (old.live a && 2 ≤ old.friendly a)).map
    fun a => p.slot a fun slot => p.dealt b a slot == "因果残片"
  let story := if 1 < b.cycle && 3 ≤ old.meter then b.living.map fun a =>
      p.slot a fun slot => p.dealt b a slot == "叙述者"
    else []
  high ++ story

def despair (p : Scope) (s : Section) : List Test :=
  let b := s.start.post
  (b.living.filter fun a => 1 < b.cycle && s.start.prior.dead.contains a).map
    fun a => p.slot a fun slot => p.dealt b a slot == "因果残片"

def host (c : Context) (p : Scope) (s : Section) (z k : String) : List Test :=
  let ghost := p.plan.y == "HSA.R3"
  let witch := p.plan.x.contains "HSA.R12"
  (p.names.filter fun a => (c.initialArea s.start.post.cycle a).all (· == z)).map fun a =>
    p.slot a fun slot =>
      let r := p.initial a slot
      r.back.isNone && ((ghost && r.front == "鬼魂" && k != "魔女") ||
        (witch && r.front == "魔女" && k != "鬼魂"))

def letters (p : Scope) (r : Read) : List Test :=
  let s := r.prior
  if p.plan.y != "LL.R5" then [] else
    ((qualificationNames p.names).filter fun a => 0 < s.count a "希").map fun a =>
      p.atRole s a (· == "关键人物")

private def losses (c : Context) (p : Scope) (s : Section) :=
  ((actualY c p s.start.post).map (individualLoss c p s.start.post)).getD []

private def pick (ts : List Test) := toString (ts.findIdx fun t => t.holds "0")

private def seek {α : Type} (xs : List α) (index : α → Nat) (n : String)
    (test : α → List Test) :=
  pick (((xs.find? (fun x => toString (index x) == n)).map test).getD [])

private def point (s : Section) := s.start.index

private def grantAt (c : Context) (p : Scope) : List Char → String
  | '希' :: '/' :: n => seek c.starts point ⟨n.reverse⟩ (hope p)
  | '绝' :: '/' :: n => seek c.starts point ⟨n.reverse⟩ (despair p)
  | _ => "0"

private def hostAt (c : Context) (p : Scope) : List Char → String
  | '魂' :: '鬼' :: b :: a :: '/' :: '区' :: '附' :: '/' :: n =>
      seek c.starts point ⟨n.reverse⟩ (fun s => host c p s ⟨[a,b]⟩ "鬼魂")
  | '女' :: '魔' :: b :: a :: '/' :: '区' :: '附' :: '/' :: n =>
      seek c.starts point ⟨n.reverse⟩ (fun s => host c p s ⟨[a,b]⟩ "魔女")
  | b :: a :: '/' :: '区' :: '附' :: '/' :: n =>
      seek c.starts point ⟨n.reverse⟩ (fun s => host c p s ⟨[a,b]⟩ "")
  | _ => "0"

/-- 在证明层给出一个总函数。G8 的尾码固定，G6 区分两种牌，附区区分
    四个实际版图与三种来源类。其余字符串不影响任何真实来源。 -/
def source (c : Context) (p : Scope) : Value
  | ⟨'来'::'源'::'/'::'G'::'8'::'/'::n⟩ =>
      seek c.events point ⟨(n.reverse.drop "/312/死时".length).reverse⟩ (deaths p)
  | ⟨'来'::'源'::'/'::'G'::'9'::'/'::'8'::'0'::'/'::'轮'::'末'::'/'::n⟩ =>
      seek c.ends point ⟨n⟩ (losses c p)
  | ⟨'来'::'源'::'/'::'G'::'6'::'/'::'授'::'牌'::'/'::n⟩ => grantAt c p n.reverse
  | ⟨'来'::'源'::'/'::'轮'::'初'::'/'::n⟩ => hostAt c p n.reverse
  | ⟨'来'::'源'::'/'::'L'::'L'::'/'::'资'::'格'::'/'::n⟩ =>
      seek c.notifications Read.index ⟨n⟩ (letters p)
  | _ => "0"

def Unique {α : Type} (xs : List α) (index : α → Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, index x = index y → x = y

structure Indexed (c : Context) : Prop where
  notifications : Unique c.notifications Read.index
  events : Unique c.events point
  ends : Unique c.ends point
  starts : Unique c.starts point

private theorem unique_reads (b : Panel) (i : Nat) (xs : List Msg) :
    Unique (records b i xs) Read.index := by
  intro x hx y hy
  obtain ⟨as,u,tail,h,rfl⟩ := (records_iff _ _ _ _).mp hx
  obtain ⟨bs,v,last,g,rfl⟩ := (records_iff _ _ _ _).mp hy
  intro same
  have l := Nat.add_left_cancel same
  obtain ⟨rfl,eq⟩ := List.append_inj (h.symm.trans g) l
  cases eq
  rfl

private theorem tail_index (b : Panel) (i : Nat) (xs : List Msg)
    {as : List Read} {x : Read} {tail : List Read}
    (h : records b i xs = as ++ x :: tail) : x.index = i + as.length := by
  induction as generalizing b i xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons a xs => simp [records] at h; rw [← h.1]; rfl
  | cons y as ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp only [records,List.cons_append,List.cons.injEq] at h
      rw [ih _ _ _ h.2,List.length_cons]; omega

private theorem unique_sections (b : Panel) (i : Nat) (xs : List Msg) (test : Read → Bool) :
    Unique (sections test (records b i xs)) point := by
  intro x hx y hy
  obtain ⟨as,u,tail,h,_,rfl⟩ := (sections_iff _ _ _).mp hx
  obtain ⟨bs,v,last,g,_,rfl⟩ := (sections_iff _ _ _).mp hy
  intro same
  change u.index = v.index at same
  rw [tail_index _ _ _ h,tail_index _ _ _ g] at same
  obtain ⟨_,eq⟩ := List.append_inj (h.symm.trans g) (Nat.add_left_cancel same)
  cases eq
  rfl

theorem extracted (h : Header) (xs : List Msg) (ls : Entries) :
    Indexed {extract h xs with letters := ls} :=
  ⟨fun x hx y hy => unique_reads {} 0 xs x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1,
    unique_sections _ _ _ _,unique_sections _ _ _ _,unique_sections _ _ _ _⟩

theorem indexed (s : Rule.Machine.State) (q : Query) (v : View) : Indexed (observed s q v) :=
  extracted _ _ _

private theorem digits {i j : Nat} (h : toString i = toString j) : i = j := by
  have eq := congrArg String.toNat? h
  rw [decimal_index,decimal_index] at eq
  exact Option.some.inj eq

private theorem seek_eq {α : Type} {xs : List α} {index : α → Nat} {x : α}
    (uniq : Unique xs index) (mem : x ∈ xs) (test : α → List Test) :
    seek xs index (toString (index x)) test = pick (test x) := by
  unfold seek
  cases found : xs.find? (fun y => toString (index y) == toString (index x)) with
  | none => exact False.elim ((List.find?_eq_none.mp found x mem) (by simp))
  | some y =>
    have key := List.find?_some found
    have same := uniq y (List.mem_of_find?_eq_some found) x mem
      (digits (beq_iff_eq.mp key))
    subst y
    rfl

variable {c : Context} {p : Scope} {s : Section} {r : Read} {y z k : String}

private theorem deaths_value (seen : Indexed c) (mem : s ∈ c.events) :
    exactValue (source c p) ("来源/" ++ (s.tag ++ "/312/死时")) = pick (deaths p s) := by
  change seek c.events point
    ⟨((((toString s.start.index).data ++ "/312/死时".data).reverse).drop "/312/死时".length).reverse⟩
    (deaths p) = _
  rw [List.reverse_append,List.drop_left' (by rw [List.length_reverse];rfl),List.reverse_reverse]
  exact seek_eq seen.events mem _

private theorem losses_value (seen : Indexed c) (mem : s ∈ c.ends)
    (current : actualY c p s.start.post = some y) :
    exactValue (source c p) ("来源/" ++ ("G9/80/轮末/" ++ toString s.start.index)) =
      pick (individualLoss c p s.start.post y) := by
  change seek c.ends point (toString (point s)) (losses c p) = _
  rw [seek_eq seen.ends mem,losses,current]; rfl

private theorem hope_value (seen : Indexed c) (mem : s ∈ c.starts) :
    exactValue (source c p) ("来源/" ++ ("G6/授牌/" ++ toString s.start.index ++ "/希")) =
      pick (hope p s) := by
  change grantAt c p ((toString (point s)).data ++ "/希".data).reverse = _
  rw [List.reverse_append]
  change seek c.starts point ⟨(toString (point s)).data.reverse.reverse⟩ (hope p) = _
  rw [List.reverse_reverse]
  exact seek_eq seen.starts mem _

private theorem despair_value (seen : Indexed c) (mem : s ∈ c.starts) :
    exactValue (source c p) ("来源/" ++ ("G6/授牌/" ++ toString s.start.index ++ "/绝")) =
      pick (despair p s) := by
  change grantAt c p ((toString (point s)).data ++ "/绝".data).reverse = _
  rw [List.reverse_append]
  change seek c.starts point ⟨(toString (point s)).data.reverse.reverse⟩ (despair p) = _
  rw [List.reverse_reverse]
  exact seek_eq seen.starts mem _

private theorem host_value (seen : Indexed c) (mem : s ∈ c.starts)
    (area : z ∈ Make.boards) (kind : k ∈ ["","鬼魂","魔女"]) :
    exactValue (source c p) ("来源/" ++ ("轮初/" ++ toString s.start.index ++ "/附区/" ++ z ++ k)) =
      pick (host c p s z k) := by
  change hostAt c p ((toString (point s)).data ++ "/附区/".data ++ z.data ++ k.data).reverse = _
  simp only [List.reverse_append]
  suffices eq : hostAt c p (k.data.reverse ++ (z.data.reverse ++
        ("/附区/".data.reverse ++ (toString (point s)).data.reverse))) =
      seek c.starts point ⟨(toString (point s)).data.reverse.reverse⟩ (fun u => host c p u z k) by
    rw [eq,List.reverse_reverse]
    exact seek_eq seen.starts mem _
  simp [Make.boards,Rule.Deal.boardNames] at area
  simp at kind
  rcases area with rfl|rfl|rfl|rfl <;> rcases kind with rfl|rfl|rfl <;> rfl

private theorem letters_value (seen : Indexed c) (mem : r ∈ c.notifications) :
    exactValue (source c p) ("来源/" ++ ("LL/资格/" ++ toString r.index)) = pick (letters p r) :=
  seek_eq seen.notifications mem (letters p)

private theorem zero : toString (0 : Nat) = "0" := by decide +kernel

def Faces (ts : List Test) := ∀ t ∈ ts, "0" ∈ t.axis.2 ∧ ∃ a, t.axis.1 = "面/" ++ a

private theorem selected_iff {ρ : Value} {key : String} {ts : List Test} (axes : Faces ts)
    (atKey : exactValue ρ ("来源/" ++ key) = pick ts) :
    Holds (exactValue ρ) (someRows key ts) ↔ Selected ts := by
  have read : ∀ t ∈ ts, exactValue ρ t.axis.1 = "0" := by
    intro t mem
    obtain ⟨_,a,eq⟩ := axes t mem
    rw [eq,← zero];rfl
  constructor
  · intro h
    obtain ⟨t,mem,hit⟩ := some_source (ρ := exactValue ρ) (key := key) (ts := ts) h
    exact ⟨t,mem,by rw [← read t mem]; exact hit⟩
  · intro yes
    let good := fun t : Test => t.holds "0"
    have bound : ts.findIdx good < ts.length := List.findIdx_lt_length.mpr yes
    apply (sources_iff _ _ _).mpr
    rw [atKey]
    refine ⟨number_index bound,?_⟩
    intro t i mem
    have atIndex : ts[i]? = some t := List.mem_zipIdx_iff_getElem?.mp mem
    have member := List.mem_of_getElem? atIndex
    rw [read _ member]
    refine ⟨(axes _ member).1,?_⟩
    intro test
    have index : ts.findIdx good = i := digits test
    subst i
    rw [List.getElem?_eq_getElem bound] at atIndex
    rw [← Option.some.inj atIndex]
    exact List.findIdx_getElem (w := bound)

def Present (p : Scope) (xs : List String) := ∀ a ∈ xs, p.options a ≠ []

theorem Present.filter {xs : List String} (h : Present p xs) {f : String → Bool} :
    Present p (xs.filter f) := fun a ha => h a (List.mem_filter.mp ha).1

theorem Present.append {xs ys : List String} (a : Present p xs) (b : Present p ys) :
    Present p (xs ++ ys) := List.forall_mem_append.mpr ⟨a,b⟩

theorem present_iff {xs ys : List String} : Present p (xs ++ ys) ↔ Present p xs ∧ Present p ys :=
  List.forall_mem_append

theorem Faces.of_map {xs : List String} {f : String → Test} (present : Present p xs)
    (isFace : ∀ a, (f a).axis = p.axis a) : Faces (xs.map f) := by
  intro t mem
  obtain ⟨a,got,rfl⟩ := List.mem_map.mp mem
  rw [isFace a,← zero]
  exact ⟨number_index (List.ne_nil_iff_length_pos.mp (present _ got)),_,rfl⟩

theorem Faces.append {xs ys : List Test} (a : Faces xs) (b : Faces ys) : Faces (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem deaths_faces (live : ∀ r, InBatch s r → Present p r.post.dead) :
    Faces (deaths p s) := by
  unfold deaths Faces
  rw [List.forall_mem_flatMap]
  intro r mem
  exact Faces.of_map (live r (List.mem_filter.mp mem)).filter (fun _ => rfl)

theorem losses_faces (b : Panel) (live : Present p (p.names ++ b.living ++ b.dead)) (y : String) :
    Faces (individualLoss c p b y) := by
  rw [present_iff,present_iff] at live
  obtain ⟨⟨names,living⟩,dead⟩ := live
  have resident := living.append (dead.filter (f := (b.zone · != "移除")))
  unfold individualLoss
  apply Faces.append
  · exact Faces.of_map dead (fun _ => rfl)
  · split <;> first
    | exact Faces.of_map living.filter (fun _ => rfl)
    | exact Faces.of_map names.filter (fun _ => rfl)
    | exact Faces.of_map resident.filter (fun _ => rfl)
    | simp [Faces]

theorem hope_faces (live : Present p s.start.post.living) : Faces (hope p s) := by
  unfold hope
  apply Faces.append
  · exact Faces.of_map live.filter (fun _ => rfl)
  · split
    · exact Faces.of_map live (fun _ => rfl)
    · simp [Faces]

theorem despair_faces (live : Present p s.start.post.living) : Faces (despair p s) :=
  Faces.of_map live.filter (fun _ => rfl)

theorem host_faces (live : Present p p.names) : Faces (host c p s z k) :=
  Faces.of_map live.filter (fun _ => rfl)

theorem letters_faces (live : Present p (qualificationNames p.names)) : Faces (letters p r) := by
  unfold letters
  split
  · simp [Faces]
  · exact Faces.of_map live.filter (fun _ => rfl)

theorem deaths_iff (seen : Indexed c) (mem : s ∈ c.events)
    (live : ∀ r, InBatch s r → Present p r.post.dead) :
    Holds (exactValue (source c p)) (someRows (s.tag ++ "/312/死时") (deaths p s)) ↔
      Selected (deaths p s) :=
  selected_iff (deaths_faces live) (deaths_value seen mem)

theorem losses_iff (seen : Indexed c) (mem : s ∈ c.ends)
    (current : actualY c p s.start.post = some y)
    (live : Present p (p.names ++ s.start.post.living ++ s.start.post.dead)) :
    Holds (exactValue (source c p)) (someRows ("G9/80/轮末/" ++ toString s.start.index)
      (individualLoss c p s.start.post y)) ↔ Selected (individualLoss c p s.start.post y) :=
  selected_iff (losses_faces _ live y) (losses_value seen mem current)

theorem hope_iff (seen : Indexed c) (mem : s ∈ c.starts)
    (live : Present p s.start.post.living) :
    Holds (exactValue (source c p)) (someRows ("G6/授牌/" ++ toString s.start.index ++ "/希")
      (hope p s)) ↔ Selected (hope p s) :=
  selected_iff (hope_faces live) (hope_value seen mem)

theorem despair_iff (seen : Indexed c) (mem : s ∈ c.starts)
    (live : Present p s.start.post.living) :
    Holds (exactValue (source c p)) (someRows ("G6/授牌/" ++ toString s.start.index ++ "/绝")
      (despair p s)) ↔ Selected (despair p s) :=
  selected_iff (despair_faces live) (despair_value seen mem)

theorem host_iff (seen : Indexed c) (mem : s ∈ c.starts)
    (area : z ∈ Make.boards) (kind : k ∈ ["","鬼魂","魔女"])
    (live : Present p p.names) :
    Holds (exactValue (source c p)) (someRows ("轮初/" ++ toString s.start.index ++ "/附区/" ++ z ++ k)
      (host c p s z k)) ↔ Selected (host c p s z k) :=
  selected_iff (host_faces live) (host_value seen mem area kind)

theorem letters_iff (seen : Indexed c) (mem : r ∈ c.notifications)
    (live : Present p (qualificationNames p.names)) :
    Holds (exactValue (source c p)) (someRows ("LL/资格/" ++ toString r.index)
      (letters p r)) ↔ Selected (letters p r) :=
  selected_iff (letters_faces (r := r) live) (letters_value seen mem)

end Joint.ModuleSupport.Origins
