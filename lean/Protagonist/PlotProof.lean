import Protagonist.PlotSupport

/-! 对实际 FS 提取、分支及资源扫描作双向核对。此处的路径指版图密约束的分配，
    只有随后原始步核验和全观察一致才是游戏历史。 -/
namespace Joint.Plot

theorem choices_iff {y : String} {x names : List String} {assigned : Assignment}
    {copy territory : Option String} {p : Choice} :
    p ∈ choices y x names assigned copy territory ↔
      p.owner ∈ owners y names ∧
      p.copy ∈ alternatives (names.contains "模仿犯") copy (names.erase "模仿犯") ∧
      p.territory ∈ alternatives (names.contains "大人物") territory Make.boards ∧
      p.rumour = x.contains "FS.R6" ∧
      ∀ ar ∈ assigned, p.assigned ar.1 = (ar.2 == "主谋") := by
  simp only [choices,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,b,hb,z,hz,h⟩
    split at h
    · rename_i ok
      cases h
      exact ⟨ha,hb,hz,rfl,by simpa [Choice.agrees,List.all_eq_true] using ok⟩
    · contradiction
  · rintro ⟨ha,hb,hz,h,ok⟩
    refine ⟨p.owner,ha,p.copy,hb,p.territory,hz,?_⟩
    rw [← h]
    have good : p.agrees assigned = true := by
      simpa [Choice.agrees,List.all_eq_true] using ok
    simp [good]

/-- 额度初值与跨轮、跨日变化。两个去向分别扣一种资源，原点不参与额度键。 -/
def Legal (p : Choice) (g : Gain) (s : Stock) (e : Edge) : Prop :=
  let r := refresh p g s
  (r.rumour = true ∧ e = ⟨g.index,g.area,s,.rumour,{r with rumour := false}⟩) ∨
  ∃ a ∈ r.available, canReach p g a = true ∧
    e = ⟨g.index,g.area,s,.master a,{r with available := r.available.erase a}⟩

theorem rows_iff {p : Choice} {g : Gain} {s : Stock} {e : Edge} :
    e ∈ rows p g s ↔ Legal p g s e := by
  simp only [rows,Legal,List.mem_append,List.mem_filterMap]
  apply or_congr
  · split <;> simp_all
  · apply exists_congr
    intro a
    apply and_congr_right
    intro _
    by_cases h : canReach p g a = true
    · simp only [h,if_true,Option.some.injEq,true_and]
      exact eq_comm
    · simp [h]

theorem Legal.input {p : Choice} {g : Gain} {s : Stock} {e : Edge}
    (h : Legal p g s e) : e.before = s := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> rfl

/-- 正扫去重只对传往下一层的余量状态做，不对有序边或原始下标做。 -/
@[simp] theorem mem_distinct {s : Stock} {xs : List Stock} : s ∈ distinct xs ↔ s ∈ xs := by
  induction xs generalizing s with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun hx => hx.elim (fun e => e.symm ▸ (show x ∈ xs from ih.mp h)) id⟩
    · simp [ih]

inductive Path (p : Choice) : Stock → List Gain → List Edge → Prop
  | stop (s : Stock) : Path p s [] []
  | next {g : Gain} {s : Stock} {e : Edge} {gs : List Gain} {es : List Edge}
      (edge : Legal p g s e) (tail : Path p e.after gs es) : Path p s (g::gs) (e::es)

theorem Path.alignment {p : Choice} {s : Stock} {gs : List Gain} {es : List Edge}
    (h : Path p s gs es) :
    es.map (fun e => (e.index,e.area)) = gs.map (fun g => (g.index,g.area)) := by
  induction h with
  | stop => rfl
  | next h _ ih =>
    rcases h with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact congrArg (_ :: ·) ih

/-- 反扫父状态恰是可用同一制作解释到末尾的正达状态。 -/
theorem parents_iff {p : Choice} {gs : List Gain} {states : List Stock} {s : Stock} :
    s ∈ (solve p gs states).parents ↔ s ∈ states ∧ ∃ es, Path p s gs es := by
  induction gs generalizing states s with
  | nil =>
    exact ⟨fun h => ⟨h,[],.stop s⟩,fun h => h.1⟩
  | cons g gs ih =>
    rw [solve]
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,ih,mem_distinct,List.mem_flatMap,
      rows_iff]
    constructor
    · rintro ⟨e,⟨⟨r,hr,step⟩,_,tail,ht⟩,rfl⟩
      rw [step.input]
      exact ⟨hr,e::tail,.next step ht⟩
    · rintro ⟨hs,_,path⟩
      cases path with
      | @next _ _ e _ es h t =>
        exact ⟨e,⟨⟨s,hs,h⟩,⟨e,⟨s,hs,h⟩,rfl⟩,es,t⟩,h.input⟩

/-- 每个指定来源必须有从真实父余量出发的整列共同支持。
    反方向同时保留共享同一后继余量的所有边。 -/
theorem edges_iff {p : Choice} {gs : List Gain} {states : List Stock} {e : Edge} :
    e ∈ (solve p gs states).edges ↔
      ∃ s ∈ states, ∃ es, Path p s gs es ∧ e ∈ es := by
  induction gs generalizing states with
  | nil =>
    constructor
    · simp [solve]
    · rintro ⟨_,_,_,path,he⟩
      cases path
      contradiction
  | cons g gs ih =>
    rw [solve]
    simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,parents_iff,ih,mem_distinct,
      List.mem_flatMap,List.mem_map,rows_iff]
    constructor
    · rintro (⟨⟨s,hs,h⟩,_,tail,t⟩ | ⟨u,⟨f,⟨s,hs,h⟩,rfl⟩,tail,t,he⟩)
      · exact ⟨s,hs,e::tail,.next h t,List.mem_cons_self⟩
      · exact ⟨s,hs,f::tail,.next h t,List.mem_cons_of_mem _ he⟩
    · rintro ⟨s,hs,_,path,he⟩
      cases path with
      | @next _ _ f _ es h t =>
        rcases List.mem_cons.mp he with eq | mem
        · subst e
          exact Or.inl ⟨⟨s,hs,h⟩,⟨f,⟨s,hs,h⟩,rfl⟩,es,t⟩
        · exact Or.inr ⟨f.after,⟨f,⟨s,hs,h⟩,rfl⟩,es,t,mem⟩

theorem support_iff {p : Choice} {gs : List Gain} {e : Edge} :
    e ∈ (supports p gs).edges ↔ ∃ es, Path p p.start gs es ∧ e ∈ es := by
  simp [supports,edges_iff]

theorem keep_iff {c : Context} {y : String} {x names : List String} {assigned : Assignment}
    {copy territory : Option String} :
    c.keep y x names assigned copy territory = true ↔ c.gains = [] ∨
    ∃ p ∈ choices y x names assigned copy territory, ∃ es, Path p p.start c.gains es := by
  simp [Context.keep,List.any_eq_true,supports,parents_iff]

/-- 原始授权实收全部一致时，入口读到的是相同的公开增量。
    选择行只需由一份制作分支、同一列不同提交逐项给出。 -/
theorem keep_exact {q : Query} {v : View} {vs : Target} {s : Rule.Machine.State}
    (cols : q.target = v :: vs) (fs : q.header.m = "FS") (hit : exactView q.target s = true)
    {y : String} {x names : List String} {assigned : Assignment} {copy territory : Option String} :
    (prepare q).keep y x names assigned copy territory = true ↔
    extract (visible s v.seat) = [] ∨
    ∃ p ∈ choices y x names assigned copy territory,
      ∃ es, Path p p.start (extract (visible s v.seat)) es := by
  rw [keep_iff,prepare_of_exact cols fs hit]

theorem keep_of_other {q : Query} (other : q.header.m ≠ "FS") (y : String)
    (x names : List String) (assigned : Assignment) (copy territory : Option String) :
    (prepare q).keep y x names assigned copy territory = true := by
  apply keep_iff.mpr
  left
  cases cols : q.target <;> simp [prepare,cols,other]

/-- 在一个资源自己的期限内，读其余量作为耗次上界。 -/
def credit : Source → Stock → Nat
  | .rumour,s => if s.rumour then 1 else 0
  | .master a,s => s.available.count a

def within (k : Source) (s : Stock) (g : Gain) : Prop :=
  g.prior.cycle = s.cycle ∧ (k ≠ .rumour → g.prior.day = s.day)

theorem Legal.dates {p : Choice} {g : Gain} {s : Stock} {e : Edge}
    (h : Legal p g s e) : e.after.cycle = g.prior.cycle ∧ e.after.day = g.prior.day := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem Legal.pays {p : Choice} {g : Gain} {s : Stock} {e : Edge}
    (h : Legal p g s e) (k : Source) :
    credit k e.after + (if e.source = k then 1 else 0) = credit k (refresh p g s) := by
  rcases h with ⟨yes,rfl⟩ | ⟨a,mem,_,rfl⟩
  · cases k <;> simp [credit,yes]
  · cases k with
    | rumour => simp [credit]
    | master b =>
      by_cases eq : a = b
      · subst b
        have pos := List.count_pos_iff.mpr mem
        simp only [credit,List.count_erase_self,if_true]
        omega
      · simp [credit,eq,Ne.symm eq]

theorem same_period {p : Choice} {g : Gain} {s : Stock} {k : Source}
    (h : within k s g) : credit k (refresh p g s) = credit k s := by
  cases k with
  | rumour => simp [credit,refresh,h.1]
  | master a => simp [credit,refresh,h.1,h.2 (by simp)]

theorem Path.budget {p : Choice} {s : Stock} {gs : List Gain} {es : List Edge}
    (h : Path p s gs es) (k : Source) (scope : ∀ g ∈ gs, within k s g) :
    (es.map Edge.source).count k ≤ credit k s := by
  induction h with
  | stop => simp
  | @next g s e gs es edge _ ih =>
    have now := scope g List.mem_cons_self
    have later : ∀ b ∈ gs, within k e.after b := by
      intro b hb
      have ok := scope b (List.mem_cons_of_mem _ hb)
      exact ⟨ok.1.trans (now.1.symm.trans edge.dates.1.symm),fun ne =>
        (ok.2 ne).trans ((now.2 ne).symm.trans edge.dates.2.symm)⟩
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    have paid := edge.pays k
    rw [same_period now] at paid
    exact Nat.le_trans (Nat.add_le_add_right (ih later) _) (Nat.le_of_eq paid)

/-- 支持是整个已收列的谓词。新增约束可以撤销前面某条来源的支持。 -/
theorem Path.cut {p : Choice} {s : Stock} {gs more : List Gain} {es : List Edge}
    (h : Path p s (gs ++ more) es) : ∃ first, Path p s gs first ∧ first <+: es := by
  induction gs generalizing s es with
  | nil => exact ⟨[],.stop s,List.nil_prefix⟩
  | cons g gs ih =>
    cases h with
    | @next _ _ e _ es step tail =>
      obtain ⟨front,hfront,suffix,eq⟩ := ih tail
      exact ⟨e::front,.next step hfront,suffix,by simp [eq]⟩

theorem keep_of_prefix {c c' : Context} {y : String} {x names : List String} {as : Assignment}
    {copy territory : Option String} (extendsGains : c.gains <+: c'.gains)
    (h : c'.keep y x names as copy territory = true) :
    c.keep y x names as copy territory = true := by
  apply keep_iff.mpr
  rcases keep_iff.mp h with noGains | ⟨p,hp,es,path⟩
  · rw [noGains] at extendsGains
    exact Or.inl (by simpa using extendsGains)
  · obtain ⟨more,eq⟩ := extendsGains
    rw [← eq] at path
    obtain ⟨front,hfront,_⟩ := path.cut
    exact Or.inr ⟨p,hp,front,hfront⟩

/-- 一条完整消息只在旧阶段为五时提供严格正差。消息下标是此授权列的原下标。 -/
def Delta (s : Public) (item : Msg × Nat) (g : Gain) : Prop :=
  let after := (panelRows item.1.2).foldl Public.write s
  item.1.1 = "盘面" ∧ s.phase = "5" ∧ g.index = item.2 ∧ g.prior = s ∧
    g.area ∈ Make.boards ∧ g.value = after.amount g.area ∧ s.amount g.area < g.value

theorem push_iff {s : Scan} {item : Msg × Nat} {g : Gain} :
    g ∈ (s.push item).rev ↔ Delta s.publicState item g ∨ g ∈ s.rev := by
  rcases item with ⟨⟨k,msg⟩,i⟩
  by_cases h : k = "盘面"
  · by_cases phase : s.publicState.phase = "5"
    · simp only [Scan.push,Delta,h,phase,bne_self_eq_false,Bool.false_eq_true,if_false,
        beq_self_eq_true,if_true,List.mem_append,List.mem_reverse,List.mem_filterMap,true_and]
      apply or_congr_left
      constructor
      · rintro ⟨z,hz,eq⟩
        split at eq
        · cases eq
          exact ⟨rfl,rfl,hz,rfl,by assumption⟩
        · contradiction
      · rcases g with ⟨n,old,z,v⟩
        dsimp only
        rintro ⟨rfl,rfl,hz,rfl,lt⟩
        exact ⟨z,hz,if_pos lt⟩
    · simp [Scan.push,Delta,h,phase]
  · simp [Scan.push,Delta,h]

/-- 保留每个前缀的旧盘，不能用整列的最终盘反推全部当日来源。 -/
def Located (s : Scan) (xs : List (Msg × Nat)) (g : Gain) : Prop :=
  ∃ pre item rest, xs = pre ++ item :: rest ∧ Delta (pre.foldl Scan.push s).publicState item g

theorem fold_iff {s : Scan} {xs : List (Msg × Nat)} {g : Gain} :
    g ∈ (xs.foldl Scan.push s).rev ↔ g ∈ s.rev ∨ Located s xs g := by
  induction xs generalizing s with
  | nil => simp [Located]
  | cons item xs ih =>
    rw [List.foldl_cons,ih,push_iff]
    constructor
    · rintro (⟨h⟩ | h)
      · rcases h with new | old
        · exact Or.inr ⟨[],item,xs,rfl,new⟩
        · exact Or.inl old
      · obtain ⟨pre,y,rest,rfl,d⟩ := h
        exact Or.inr ⟨item::pre,y,rest,rfl,d⟩
    · rintro (old | ⟨pre,y,rest,eq,d⟩)
      · exact Or.inl (Or.inr old)
      · cases pre with
        | nil =>
          cases eq
          exact Or.inl (Or.inl d)
        | cons x pre =>
          cases eq
          exact Or.inr ⟨pre,y,rest,rfl,d⟩

theorem extract_iff {msgs : List Msg} {g : Gain} :
    g ∈ extract msgs ↔ Located {} msgs.zipIdx g := by
  simp [extract,fold_iff]

theorem strict {msgs : List Msg} {g : Gain} (h : g ∈ extract msgs) :
    msgs[g.index]?.map Prod.fst = some "盘面" ∧ g.prior.phase = "5" ∧
    g.area ∈ Make.boards ∧ g.prior.amount g.area < g.value := by
  obtain ⟨pre,item,rest,atIndex,d⟩ := extract_iff.mp h
  obtain ⟨panel,phase,index,old,z,_,lt⟩ := d
  have mem : item ∈ msgs.zipIdx := by rw [atIndex]; simp
  rw [index,old,List.mem_zipIdx_iff_getElem?.mp mem]
  exact ⟨congrArg some panel,phase,z,lt⟩

theorem scan_prefix {xs : List (Msg × Nat)} {s : Scan} :
    s.rev.reverse <+: (xs.foldl Scan.push s).rev.reverse := by
  induction xs generalizing s with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    apply List.IsPrefix.trans _ (ih (s := s.push x))
    simp only [Scan.push]
    split
    · exact List.prefix_rfl
    · simp [List.reverse_append]

theorem extract_prefix {a b : List Msg} (h : a <+: b) : extract a <+: extract b := by
  obtain ⟨more,rfl⟩ := h
  rw [extract,extract,List.zipIdx_append,List.foldl_append]
  exact scan_prefix

/-- 真实追加只取同一授权首列。这里保持同一制作约束，不能拿结论跨授权复用。 -/
theorem prepare_prefix {new old : Query} (extension : new.extendsOld old = true) :
    (prepare old).gains <+: (prepare new).gains := by
  simp only [Query.extendsOld,Bool.and_eq_true,decide_eq_true_eq] at extension
  have header := extension.1.1.1.2
  have seats := extension.1.2
  have msgs := extension.2
  cases oldRows : old.target with
  | nil => simp [prepare,oldRows]
  | cons x xs =>
    cases newRows : new.target with
    | nil => simp [oldRows,newRows] at seats
    | cons y ys =>
      have pre := List.all_eq_true.mp msgs (x,y) (by simp [oldRows,newRows])
      simp only [Bool.and_eq_true,decide_eq_true_eq] at pre
      simp only [prepare,newRows,oldRows,header]
      split
      · exact extract_prefix pre.1.2
      · exact List.prefix_rfl

theorem origins_iff {p : Choice} {g : Gain} {a : String} :
    canReach p g a = true ↔
      ∃ home, g.prior.live.lookup a = some home ∧
        (home = g.area ∨
          (a = "大人物" ∧ g.prior.territory.or p.territory = some g.area) ∨
          (a = "UP主" ∧ ∃ b ∈ g.prior.attached, g.prior.live.lookup b = some g.area)) := by
  unfold canReach
  cases h : g.prior.live.lookup a <;> simp [h,List.any_eq_true,or_assoc]

theorem owner_ne_copy {y : String} {names : List String} {a : Option String}
    (h : a ∈ owners y names) : a ≠ some "模仿犯" := by
  intro eq
  subst a
  unfold owners at h
  split at h
  · split at h <;> simp at h
  · simp [Make.ordinary] at h

theorem one_card {y : String} {x names : List String} {assigned : Assignment}
    {copy territory : Option String} {p : Choice}
    (h : p ∈ choices y x names assigned copy territory) (k : Source) :
    credit k p.start ≤ 1 := by
  have ok := owner_ne_copy (choices_iff.mp h).1
  cases k with
  | rumour => simp [credit,Choice.start]; split <;> decide
  | master a =>
    have single (b : String) : [b].count a ≤ 1 := List.count_le_length
    simp only [credit,Choice.start,Choice.holders]
    cases eq : p.owner with
    | none =>
      simp only [Option.toList,List.map_nil]
      split
      · exact single _
      · simp
    | some b =>
      have clean : b ≠ "模仿犯" := by simp [eq] at ok; exact ok
      have ne : (if b = "临时工" then "临时工？" else b) ≠ "模仿犯" := by split <;> simp [clean]
      simp only [Option.toList,List.map_cons,List.map_nil,beq_iff_eq]
      split
      · by_cases same : a = "模仿犯"
        · subst a; simp [ne]
        · simp [Ne.symm same]; exact single _
      · exact single _

theorem initial_refresh (p : Choice) (g : Gain) (k : Source) :
    credit k (refresh p g p.start) = credit k p.start := by
  cases k <;> simp [credit,refresh,Choice.start]

/-- 一整轮的流言，或同一天同一实际主谋，至多占用一次。起点取本次扫描的真实初额。 -/
theorem period_quota {y : String} {x names : List String} {assigned : Assignment}
    {copy territory : Option String} {p : Choice} {g : Gain} {gs : List Gain} {es : List Edge}
    (allowed : p ∈ choices y x names assigned copy territory)
    (h : Path p p.start (g::gs) es) (k : Source)
    (period : ∀ b ∈ gs, b.prior.cycle = g.prior.cycle ∧ (k ≠ .rumour → b.prior.day = g.prior.day)) :
    (es.map Edge.source).count k ≤ 1 := by
  cases h with
  | @next _ _ e _ tail edge path =>
    have scope : ∀ b ∈ gs, within k e.after b := by
      intro b hb
      exact ⟨(period b hb).1.trans edge.dates.1.symm,fun ne => ((period b hb).2 ne).trans edge.dates.2.symm⟩
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    have paid := edge.pays k
    rw [initial_refresh] at paid
    apply Nat.le_trans _ (one_card allowed k)
    exact Nat.le_trans (Nat.add_le_add_right (path.budget k scope) _) (Nat.le_of_eq paid)

end Joint.Plot
