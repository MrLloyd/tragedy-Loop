import Inverse.Solve

/-! 对应 docs/inverse/incremental.md。原始状态只在暂停处保留。
    不要求一条观察前缀能在所有路径的边界上截出。 -/
namespace Inverse.Incremental
open Lean Rule Rule.Machine

structure Node (a : Audience) where
  w : Witness
  state : State
  view : Result String
  valid : view = observeHistory a w.config state

variable {a : Audience}

def node (a : Audience) (w : Witness) (s : State) : Node a :=
  ⟨w,s,observeHistory a w.config s,rfl⟩

abbrev Item := Result (String × Witness)

inductive Job (a : Audience) where
  | seen (item : Item)
  | hold (x : Node a) (budget : Nat)

abbrev Forest (a : Audience) := List (Job a)

def Node.item (x : Node a) : Item := x.view.map (·,x.w)

def Job.item : Job a → Item
  | .seen v => v
  | .hold x _ => x.item

def readItem (h : String) : Item → Hits
  | .error e => [.error e]
  | .ok (v,w) => if v = h then [.ok w] else []

def output (h : String) (xs : Forest a) : Hits :=
  xs.flatMap fun j => readItem h j.item

def matchesView (h : String) (x : Node a) : Bool :=
  x.view.toOption == some h

/-- 遇到相等的完整观察，保留所有尚未使用的步数。 -/
def visit (h : String) (x : Node a) : Nat → Forest a
  | 0 => [.hold x 0]
  | b+1 =>
    if matchesView h x then [.hold x (b+1)]
    else .seen x.item :: (children Round.program x.state).flatMap fun t =>
      visit h (node a x.w t) b

def resume (h : String) : Job a → Forest a
  | .seen v => [.seen v]
  | .hold x b => visit h x b

/-- q 为未来还可追加的步数。当前已展开节点只覆盖自身。 -/
def covers (q : Nat) (h key : String) : Job a → Prop
  | .seen v => found (readItem h v) key
  | .hold x b =>
    ∃ k, k ≤ b+q ∧ ∃ t ∈ layer Round.program x.state k,
      observeHistory a x.w.config t = .ok h ∧ x.w.key = key

def covered (q : Nat) (h key : String) (xs : Forest a) : Prop :=
  ∃ j ∈ xs, covers q h key j

theorem found_flat {α : Type} {xs : List α} {f : α → Hits} {key : String} :
    found (xs.flatMap f) key ↔ ∃ x ∈ xs, found (f x) key := by
  simp only [found, List.mem_flatMap]
  constructor
  · rintro ⟨c,x,m,h⟩; exact ⟨x,m,c,h⟩
  · rintro ⟨x,m,c,h⟩; exact ⟨c,x,m,h⟩

theorem covered_flat {α : Type} {xs : List α} {f : α → Forest a} {q h key} :
    covered q h key (xs.flatMap f) ↔ ∃ x ∈ xs, covered q h key (f x) := by
  simp only [covered,List.mem_flatMap]
  constructor
  · rintro ⟨j,⟨x,m,h⟩,p⟩; exact ⟨x,m,j,h,p⟩
  · rintro ⟨x,m,j,h,p⟩; exact ⟨j,⟨x,m,h⟩,p⟩

theorem read_node (x : Node a) (h key : String) :
    found (readItem h x.item) key ↔
    observeHistory a x.w.config x.state = .ok h ∧ x.w.key = key := by
  rw [← x.valid]
  unfold Node.item
  cases x.view with
  | error e => simp [Except.map,readItem,found]
  | ok v =>
    cases hw : x.w with
    | mk k c =>
      by_cases e : v = h
      · simp [Except.map,readItem,found,e,eq_comm]
      · simp [Except.map,readItem,found,e]

/-- 按第一条原始边拆分原层。 -/
theorem layer_first (s : State) (k : Nat) :
    layer Round.program s (k+1) =
    (children Round.program s).flatMap (fun t => layer Round.program t k) := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    rw [layer,ih,List.flatMap_assoc]
    rfl

theorem split (x : Node a) (b q : Nat) (h key : String) :
    covers q h key (.hold x (b+1)) ↔
    found (readItem h x.item) key ∨
      ∃ t ∈ children Round.program x.state, covers q h key (.hold (node a x.w t) b) := by
  rw [read_node]
  simp only [covers,node]
  constructor
  · rintro ⟨k,hk,t,ht,v,e⟩
    cases k with
    | zero =>
      simp [layer] at ht
      exact .inl ⟨ht ▸ v, e⟩
    | succ k =>
      rw [layer_first] at ht
      obtain ⟨u,m,n⟩ := List.mem_flatMap.mp ht
      exact .inr ⟨u,m,k,by omega,t,n,v,e⟩
  · rintro (⟨v,e⟩ | ⟨u,m,k,hk,t,n,v,e⟩)
    · exact ⟨0,by omega,_,by simp [layer],v,e⟩
    · exact ⟨k+1,by omega,t,by rw [layer_first]; exact List.mem_flatMap.mpr ⟨u,m,n⟩,v,e⟩

/-- 无论以后查什么历史、追加多少预算，暂停与展开均不损失可达证人。 -/
theorem visit_preserves (target h key : String) (q : Nat) (x : Node a) (b : Nat) :
    covered q h key (visit target x b) ↔ covers q h key (.hold x b) := by
  induction b generalizing x with
  | zero => simp [visit,covered]
  | succ b ih =>
    rw [visit]
    split
    · simp [covered]
    · rw [split]
      change covered _ _ _ (_ :: _) ↔ _
      rw [show ∀ (j : Job a) ys, covered q h key (j :: ys) ↔
        covers q h key j ∨ covered q h key ys from by
          intros; simp [covered,or_and_right,exists_or]]
      rw [covered_flat]
      simp only [ih,covers]

theorem visit_reads (h key : String) (x : Node a) (b : Nat) :
    found (output h (visit h x b)) key ↔ covers 0 h key (.hold x b) := by
  induction b generalizing x with
  | zero =>
    simp [visit,output,Job.item,read_node,covers,layer]
  | succ b ih =>
    rw [visit]
    split
    next he =>
      have v : observeHistory a x.w.config x.state = .ok h := by
        rw [← x.valid]
        unfold matchesView at he
        cases hv : x.view <;> simp [hv,Except.toOption] at he ⊢
        exact he
      simp only [output,List.flatMap_singleton,Job.item,read_node,v,true_and,covers]
      constructor
      · intro e; exact ⟨0,by omega,_,by simp [layer],v,e⟩
      · rintro ⟨_,_,_,_,_,e⟩; exact e
    next =>
      rw [split]
      have out : ∀ (j : Job a) ys, found (output h (j :: ys)) key ↔
          found (readItem h j.item) key ∨ found (output h ys) key := by
        intros; simp only [output,found_flat,List.mem_cons,or_and_right,exists_or]; simp
      rw [out]
      simp only [output,List.flatMap_assoc,found_flat] at ih ⊢
      simp only [ih]
      rfl

theorem resume_preserves (target h key : String) (q : Nat) (xs : Forest a) :
    covered q h key (xs.flatMap (resume target)) ↔ covered q h key xs := by
  rw [covered_flat]
  apply exists_congr
  intro j
  cases j with
  | seen => simp [resume,covered]
  | hold => simp only [resume,visit_preserves]

theorem resume_reads (h key : String) (xs : Forest a) :
    found (output h (xs.flatMap (resume h))) key ↔ covered 0 h key xs := by
  have eq : output h (xs.flatMap (resume h)) =
      xs.flatMap (fun j => output h (resume h j)) := by simp only [output,List.flatMap_assoc]
  rw [eq,found_flat]
  apply exists_congr
  intro j
  cases j with
  | seen => simp [resume,output,covers,Job.item]
  | hold => simp only [resume,visit_reads]

def root (a : Audience) (n : Nat) : Forest a :=
  match Json.parse (decode n) with
  | .error _ => []
  | .ok c =>
    match Casting.parse c with
    | .error _ => []
    | .ok r =>
      match start c with
      | .error e => [.seen (.error e)]
      | .ok s => [.hold (node a ⟨scriptKey r,c⟩ s) 0]

theorem root_iff (a : Audience) (n q : Nat) (h key : String) :
    covered q h key (root a n) ↔ ∃ k, k ≤ q ∧ found (cell a h n k) key := by
  unfold root cell
  cases Json.parse (decode n) with
  | error => simp [covered,found]
  | ok c =>
    simp only [scan_iff]
    cases hr : Casting.parse c with
    | error => simp [covered]
    | ok r =>
      cases hs : start c with
      | error => simp [covered,covers,found,readItem]
      | ok s => simp [covered,covers,node]

def liftJob : Job a → Job a
  | .seen v => .seen v
  | .hold x b => .hold x (b+1)

theorem lift_iff (xs : Forest a) (q : Nat) (h key : String) :
    covered q h key (xs.map liftJob) ↔ covered (q+1) h key xs := by
  have aux : covered q h key (xs.map liftJob) ↔ ∃ j ∈ xs, covers q h key (liftJob j) := by
    constructor
    · rintro ⟨j,m,p⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      exact ⟨i,hi,p⟩
    · rintro ⟨j,m,p⟩; exact ⟨_,List.mem_map_of_mem m,p⟩
  rw [aux]
  apply exists_congr
  intro j
  cases j <;> simp [liftJob,covers,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem covered_append (xs ys : Forest a) (q : Nat) (h key : String) :
    covered q h key (xs ++ ys) ↔ covered q h key xs ∨ covered q h key ys := by
  simp [covered,or_and_right,exists_or]

/-- 对所有以后可能查询的观察与额外预算，覆盖已引入根的全部相应层。 -/
def Exact (ws : List String) (d : Nat) (xs : Forest a) : Prop :=
  ∀ q h key, covered q h key xs ↔
    (∃ n, n ≤ d ∧ ∃ k, n+k ≤ d+q ∧ found (cell a h n k) key) ∨
    ∃ w ∈ ws, ∃ k, k ≤ d+q ∧ found (cell a h (encode w) k) key

/-- 只有经构造证明覆盖性的进度才能用于续算。 -/
structure Cache (a : Audience) (ws : List String) where
  depth : Nat
  jobs : Forest a
  exact : Exact ws depth jobs

variable {ws : List String}

def initial (a : Audience) (ws : List String) : Cache a ws :=
  ⟨0,root a 0 ++ ws.flatMap (fun w => root a (encode w)),by
    intro q h key
    simp [covered_append,covered_flat,root_iff]⟩

def bump (c : Cache a ws) : Cache a ws :=
  ⟨c.depth+1,c.jobs.map liftJob ++ root a (c.depth+1),by
    intro q h key
    rw [covered_append,lift_iff,c.exact,root_iff]
    constructor
    · rintro ((⟨n,hn,k,hk,p⟩ | ⟨w,hw,k,hk,p⟩) | ⟨k,hk,p⟩)
      · exact .inl ⟨n,by omega,k,by omega,p⟩
      · exact .inr ⟨w,hw,k,by omega,p⟩
      · exact .inl ⟨_,Nat.le_refl _,k,by omega,p⟩
    · rintro (⟨n,hn,k,hk,p⟩ | ⟨w,hw,k,hk,p⟩)
      · by_cases m : n ≤ c.depth
        · exact .inl (.inl ⟨n,m,k,by omega,p⟩)
        · have e : n = c.depth+1 := by omega
          subst n
          exact .inr ⟨k,by omega,p⟩
      · exact .inl (.inr ⟨w,hw,k,by omega,p⟩)⟩

def raiseBy (c : Cache a ws) : Nat → Cache a ws
  | 0 => c
  | n+1 => raiseBy (bump c) n

theorem depth_raise (c : Cache a ws) (n : Nat) :
    (raiseBy c n).depth = c.depth+n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [raiseBy,ih]; simp only [bump]; omega

theorem stage_cover (c : Cache a ws) (h key : String) :
    covered 0 h key c.jobs ↔ key ∈ keys (stage a h ws c.depth) := by
  rw [c.exact,stage_iff]
  constructor
  · rintro (⟨n,hn,k,hk,p⟩ | ⟨w,hw,k,hk,p⟩)
    · refine ⟨n+k,by omega,.inl ?_⟩
      obtain ⟨j,m⟩ := p
      refine ⟨j,List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩⟩
      simpa [Nat.add_sub_cancel_left] using m
    · exact ⟨k,hk,.inr ⟨w,hw,p⟩⟩
  · rintro ⟨i,hi,(⟨j,m⟩ | ⟨w,hw,p⟩)⟩
    · obtain ⟨n,mn,p⟩ := List.mem_flatMap.mp m
      have := List.mem_range.mp mn
      exact .inl ⟨n,by omega,i-n,by omega,j,p⟩
    · exact .inr ⟨w,hw,i,hi,p⟩

def settle (c : Cache a ws) (h : String) : Cache a ws :=
  ⟨c.depth,c.jobs.flatMap (resume h),by
    intro q v key
    rw [resume_preserves,c.exact]⟩

/-- 只传入追加的阶段数。返回的缓存可再次递归使用。 -/
def query (c : Cache a ws) (h : String) (extra : Nat) : Cache a ws × Hits :=
  let next := settle (raiseBy c extra) h
  (next,output h next.jobs)

theorem query_depth (c : Cache a ws) (h : String) (extra : Nat) :
    (query c h extra).1.depth = c.depth + extra := depth_raise c extra

theorem query_stage (c : Cache a ws) (h key : String) (extra : Nat) :
    key ∈ keys (query c h extra).2 ↔
    key ∈ keys (stage a h ws (c.depth + extra)) := by
  rw [mem_keys,← depth_raise c extra,← stage_cover]
  exact resume_reads h key (raiseBy c extra).jobs

theorem query_exact (c : Cache a ws) (h key : String) :
    (∃ extra, key ∈ keys (query c h extra).2) ↔ Solution a h key := by
  simp only [query_stage]
  constructor
  · rintro ⟨e,p⟩; exact (solve_exact ws).mp ⟨_,p⟩
  · intro p
    obtain ⟨d,m⟩ := (solve_exact ws).mpr p
    exact ⟨d,persists (by omega) m⟩

/-- 协议的绝对阶段。调用处检查阶段不回退。 -/
def atStage (c : Cache a ws) (h : String) (d : Nat) :=
  query c h (d - c.depth)

theorem atStage_depth (c : Cache a ws) (h : String) {d : Nat} (hd : c.depth ≤ d) :
    (atStage c h d).1.depth = d := by
  rw [atStage,query_depth,Nat.add_sub_of_le hd]

theorem atStage_iff (c : Cache a ws) (h key : String) {d : Nat} (hd : c.depth ≤ d) :
    key ∈ keys (atStage c h d).2 ↔ key ∈ keys (stage a h ws d) := by
  rw [atStage,query_stage,Nat.add_sub_of_le hd]

theorem atStage_exact (c : Cache a ws) (h key : String) :
    (∃ d, c.depth ≤ d ∧ key ∈ keys (atStage c h d).2) ↔ Solution a h key := by
  rw [← query_exact c]
  constructor
  · rintro ⟨d,_,p⟩; exact ⟨d-c.depth,p⟩
  · rintro ⟨e,p⟩
    refine ⟨c.depth+e,by omega,?_⟩
    simpa [atStage,Nat.add_sub_cancel_left] using p

end Inverse.Incremental
