import Protagonist.Frontier
import Protagonist.HistoryProof

/-! 固定一个合法原串的已生成状态和未决域。快速轮只要求保真，
    完整轮对每条尚未抵达的相容路径至少补齐一个前缀。 -/
namespace Joint.Frontier
open Rule Machine

private theorem norm_total {c s} (reach : GameReach c s) :
    ∃ n, normalize Round.program s = .ok n := by
  cases win : outcome s with
  | some _ =>
    refine ⟨none,?_⟩
    unfold outcome at win
    split at win <;> simp_all [normalize]
  | none =>
    obtain ⟨_,_,edge⟩ := reachable_progress c s reach win
    obtain ⟨n,hn,_,_⟩ := edge_iff.mp edge
    exact ⟨_,hn⟩

private theorem exec_total {c s n l} (reach : GameReach c s)
    (hn : normalize Round.program s = .ok (some n)) (mem : l ∈ n.labels) :
    ∃ t, execute Round.program s n l = .ok t := by
  have win : outcome s = none := by
    unfold outcome
    split
    · rename_i he
      simp [normalize,he] at hn
    · rfl
  obtain ⟨xs,en,_,valid⟩ := (reachable_modes c s reach win).1
  have eq : n.labels = xs := by simpa [enabled,hn,Except.map] using en
  obtain ⟨t,stepOk⟩ := (valid l).mp (eq ▸ mem)
  obtain ⟨m,hm,_,run⟩ := edge_iff.mp stepOk
  rw [hn] at hm
  cases hm
  exact ⟨t,run⟩

/-- 正规形与前缀同源。部分行只从同一正规形取余集。 -/
def Regular (x : Leaf) : Prop :=
  ∀ n ls, x.rest = some (n,ls) → normalize Round.program x.state = .ok (some n)

def Pending (x : Leaf) (l : Label) : Prop :=
  ∀ n ls, x.rest = some (n,ls) → l ∉ ls

structure Good (c : Lean.Json) (root : State) (a : Deck) : Prop where
  init : Flow.beginGame Round.program Round.extra c = .ok root
  base : root ∈ a.states
  total : a.failed = false
  sound : ∀ s ∈ a.states, Reach Round.program root s
  regular : ∀ x ∈ a.todo, Regular x
  gap : ∀ s ∈ a.states, ∀ l t, step Round.program s l = .ok t →
    t ∈ a.states ∨ ∃ x ∈ a.todo, x.state = s ∧ Pending x l

theorem seed_good {c root} (init : Flow.beginGame Round.program Round.extra c = .ok root) :
    Good c root (.seed root) := by
  refine ⟨init,by simp [Deck.states,Deck.seed],rfl,?_,?_,?_⟩
  · intro s hs
    simp [Deck.states,Deck.seed] at hs
    subst s
    exact .initial
  · simp [Deck.seed,Regular]
  · intro s hs l t _
    simp [Deck.states,Deck.seed] at hs
    subst s
    exact .inr ⟨⟨root,none⟩,by simp [Deck.seed],rfl,by simp [Pending]⟩

private theorem join_state (a b : Deck) (s : State) :
    s ∈ (a.join b).states ↔ s ∈ a.states ∨ s ∈ b.states := by
  simp only [Deck.join,Deck.states,List.map_append,List.mem_append]
  exact or_or_or_comm

private theorem todo_state {a : Deck} {x : Leaf} (hx : x ∈ a.todo) :
    x.state ∈ a.states := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hx,rfl⟩)

private theorem edges_child {s n ls x} :
    x ∈ (edges s n ls).todo ↔
      ∃ l ∈ ls, ∃ t, execute Round.program s n l = .ok t ∧ x = ⟨t,none⟩ := by
  induction ls with
  | nil => simp [edges]
  | cons l ls ih =>
    simp only [edges,Deck.join,List.mem_append,ih]
    cases e : execute Round.program s n l <;> simp [child,Deck.seed,e]

private theorem edges_states (s n ls) : (edges s n ls).settled = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [edges,Deck.join,ih]
    cases execute Round.program s n l <;> rfl

private theorem edges_state {s n ls u} :
    u ∈ (edges s n ls).states ↔ ∃ l ∈ ls, execute Round.program s n l = .ok u := by
  simp only [Deck.states,edges_states,List.map_nil,List.append_nil,List.mem_map,edges_child]
  constructor
  · rintro ⟨x,⟨l,h,t,e,rfl⟩,rfl⟩
    exact ⟨l,h,e⟩
  · rintro ⟨l,h,e⟩
    exact ⟨⟨u,none⟩,⟨l,h,u,e,rfl⟩,rfl⟩

private theorem edges_total {c s n ls} (reach : GameReach c s)
    (hn : normalize Round.program s = .ok (some n)) (legal : ls ⊆ n.labels) :
    (edges s n ls).failed = false := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨u,ok⟩ := exec_total reach hn (legal (List.mem_cons_self ..))
    simp only [edges,Deck.join,ok,child,Deck.seed,Bool.false_or]
    exact ih fun _ h => legal (List.mem_cons_of_mem _ h)

private structure Part (root : State) (fast : Bool) (h : Target) (x : Leaf) (b : Deck) : Prop where
  total : b.failed = false
  sound : ∀ s ∈ b.states, Reach Round.program root s
  regular : ∀ y ∈ b.todo, Regular y
  keepState : x.state ∈ b.states
  extra : ∀ s ∈ b.states, s = x.state ∨ (⟨s,none⟩ : Leaf) ∈ b.todo
  pass : ∀ l t, Pending x l → step Round.program x.state l = .ok t →
    t ∈ b.states ∨ ((fast = true ∨ fits h x.state = false) ∧
      ∃ y ∈ b.todo, y.state = x.state ∧ Pending y l)

private theorem part_keep {root x fast h} (r : Reach Round.program root x.state)
    (reg : Regular x) (why : fast = true ∨ fits h x.state = false) :
    Part root fast h x (keep x) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simpa [keep,Deck.states] using r
  · simpa [keep] using reg
  · simp [keep,Deck.states]
  · simp [keep,Deck.states]
  · exact fun l _ p _ => .inr ⟨why,x,by simp [keep],rfl,p⟩

private theorem part_end {root x fast h} (r : Reach Round.program root x.state)
    (hn : normalize Round.program x.state = .ok none) :
    Part root fast h x (close x.state none) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simpa [close,Deck.states] using r
  · simp [close]
  · simp [close,Deck.states]
  · simp [close,Deck.states]
  · intro l t _ e
    obtain ⟨n,ok,_⟩ := edge_iff.mp e
    rw [hn] at ok
    cases ok

private theorem part_edges {c root x fast h n ls} (b : Deck)
    (init : Flow.beginGame Round.program Round.extra c = .ok root)
    (r : Reach Round.program root x.state)
    (hn : normalize Round.program x.state = .ok (some n))
    (legal : ls ⊆ n.labels)
    (total : b.failed = false) (only : ∀ t, t ∈ b.states ↔ t = x.state)
    (reg : ∀ y ∈ b.todo, Regular y)
    (pass : ∀ l ∈ n.labels, Pending x l → l ∉ ls →
        fast = true ∧ ∃ y ∈ b.todo, y.state = x.state ∧ Pending y l) :
    Part root fast h x (b.join (edges x.state n ls)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have e := edges_total ⟨root,init,r⟩ hn legal
    simp [Deck.join,total,e]
  · intro s hs
    rcases (join_state ..).mp hs with old | new
    · rw [(only s).mp old]
      exact r
    · obtain ⟨l,mem,e⟩ := edges_state.mp new
      exact .extend r (edge_iff.mpr ⟨n,hn,legal mem,e⟩)
  · intro y hy
    rcases List.mem_append.mp hy with old | new
    · exact reg y old
    · obtain ⟨_,_,_,_,rfl⟩ := edges_child.mp new
      simp [Regular]
  · exact (join_state ..).mpr (.inl ((only _).mpr rfl))
  · intro s hs
    rcases (join_state ..).mp hs with old | new
    · exact .inl ((only _).mp old)
    · obtain ⟨l,mem,e⟩ := edges_state.mp new
      exact .inr (List.mem_append_right _ (edges_child.mpr ⟨l,mem,s,e,rfl⟩))
  · intro l t p e
    obtain ⟨m,he,hl,ok⟩ := edge_iff.mp e
    rw [hn] at he
    cases he
    by_cases present : l ∈ ls
    · exact .inl ((join_state ..).mpr (.inr (edges_state.mpr ⟨_,present,ok⟩)))
    · obtain ⟨hf,y,hy,eq,rest⟩ := pass l hl p present
      exact .inr ⟨.inl hf,y,List.mem_append_left _ hy,eq,rest⟩

private theorem part_advance {c root x} (init : Flow.beginGame Round.program Round.extra c = .ok root)
    (r : Reach Round.program root x.state) (reg : Regular x) (fast h) :
    Part root fast h x (advance fast h x) := by
  unfold advance
  split
  · rename_i stop
    exact part_keep r reg (by cases fast <;> simp_all)
  · cases e : x.rest with
    | none =>
      obtain ⟨n,hn⟩ := norm_total ⟨root,init,r⟩
      rw [hn]
      cases n with
      | none => exact part_end r hn
      | some n =>
        cases fast
        · refine part_edges _ init r hn (fun _ p => (Space.mem_uniq ..).mp p) rfl
            (by simp [Deck.states,close]) (by simp [close]) ?_
          exact fun _ hl _ neg => False.elim (neg ((Space.mem_uniq ..).mpr hl))
        · refine part_edges _ init r hn
            (fun _ p => choicesWith_subset ((Space.mem_uniq ..).mp p)) rfl
            (by simp [Deck.states,keep]) (by simp [keep,Regular,hn]) ?_
          intro l _ _ neg
          exact ⟨rfl,⟨x.state,some (n,nextRows {} h x.state n)⟩,by simp [keep],rfl,
            by simp [Pending,neg]⟩
    | some p =>
      obtain ⟨n,ls⟩ := p
      have hn := reg n ls e
      cases fast
      · refine part_edges _ init r hn ?_ rfl (by simp [Deck.states,close]) (by simp [close]) ?_
        · exact fun _ hp => (List.mem_filter.mp ((Space.mem_uniq ..).mp hp)).1
        · intro l mem pen neg
          have missed := pen n ls e
          exact False.elim (neg ((Space.mem_uniq ..).mpr
            (List.mem_filter.mpr ⟨mem,by simp [missed]⟩)))
      · exact part_keep r reg (.inl rfl)

private theorem sweep_states {fast h xs t} :
    t ∈ (sweep fast h xs).states ↔ ∃ x ∈ xs, t ∈ (advance fast h x).states := by
  induction xs with
  | nil => simp [sweep,Deck.states]
  | cons x xs ih => simp [sweep,join_state,ih]

private theorem sweep_todo {fast h xs y} :
    y ∈ (sweep fast h xs).todo ↔ ∃ x ∈ xs, y ∈ (advance fast h x).todo := by
  induction xs with
  | nil => simp [sweep]
  | cons x xs ih => simp [sweep,Deck.join,ih]

private theorem sweep_total {fast h xs}
    (all : ∀ x ∈ xs, (advance fast h x).failed = false) : (sweep fast h xs).failed = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sweep]
    have h1 := all x (List.mem_cons_self ..)
    have h2 := ih fun _ hx => all _ (List.mem_cons_of_mem _ hx)
    simp [Deck.join,h1,h2]

private theorem wave_todo {fast h a y} :
    y ∈ (wave fast h a).todo ↔ ∃ x ∈ a.todo, y ∈ (advance fast h x).todo := by
  simp only [wave,Deck.join,List.append_nil,sweep_todo]

private theorem wave_states {fast h a t} :
    t ∈ (wave fast h a).states ↔
      (∃ x ∈ a.todo, t ∈ (advance fast h x).states) ∨ t ∈ a.settled.map Prod.fst := by
  rw [wave,join_state,sweep_states]
  simp only [Deck.states,List.map_nil,List.nil_append]

namespace Good

variable {c : Lean.Json} {root : State} {a : Deck}

/-- 未决部分只量化现有叶上尚无子节点的真实入边，并允许子树中的任意有限停点。 -/
def Residual (a : Deck) (t : State) : Prop :=
  ∃ x ∈ a.todo, ∃ l u, Pending x l ∧ step Round.program x.state l = .ok u ∧
    u ∉ a.states ∧ Reach Round.program u t

/-- 已生成和未决共同覆盖完整原始历史。任意目标都可再取 exactView 的逆像。
    父节点本身即使已命中，仍可能有未决的静默后继。 -/
theorem partition (g : Good c root a) (t : State) :
    Reach Round.program root t ↔ t ∈ a.states ∨ Residual a t := by
  constructor
  · intro path
    induction path with
    | initial => exact .inl g.base
    | @extend s u l _ e ih =>
      by_cases present : u ∈ a.states
      · exact .inl present
      · right
        rcases ih with here | ⟨x,hx,k,v,p,edge,no,r⟩
        · obtain ⟨x,hx,eq,p⟩ := (g.gap _ here l u e).resolve_left present
          exact ⟨x,hx,l,u,p,by rw [eq]; exact e,present,.initial⟩
        · exact ⟨x,hx,k,v,p,edge,no,.extend r e⟩
  · rintro (present | ⟨x,hx,l,u,_,e,_,rest⟩)
    · exact g.sound _ present
    · have prefixReach := Reach.extend (g.sound _ (todo_state hx)) e
      obtain ⟨pre,hpre⟩ := reach_replay prefixReach
      obtain ⟨post,hpost⟩ := reach_replay rest
      exact replay_reach (xs := pre ++ post) (by rw [replay_add,hpre]; exact hpost)

private theorem part (g : Good c root a) (fast h) {x} (hx : x ∈ a.todo) :
    Part root fast h x (advance fast h x) :=
  part_advance g.init (g.sound x.state (todo_state hx)) (g.regular x hx) fast h

theorem wave_more (g : Good c root a) (fast h) :
    a.states ⊆ (wave fast h a).states := by
  intro t ht
  apply wave_states.mpr
  rcases List.mem_append.mp ht with he | he
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact .inl ⟨x,hx,(g.part fast h hx).keepState⟩
  · exact .inr he

private theorem wave_pass (g : Good c root a) (fast h) {s l t}
    (hs : s ∈ a.states) (e : step Round.program s l = .ok t) :
    t ∈ (wave fast h a).states ∨ ((fast = true ∨ fits h s = false) ∧
      ∃ y ∈ (wave fast h a).todo, y.state = s ∧ Pending y l) := by
  rcases g.gap _ hs l t e with mem | ⟨x,hx,rfl,pend⟩
  · exact .inl (g.wave_more fast h mem)
  · rcases (g.part fast h hx).pass l t pend e with here | ⟨stop,y,hy,eq,wait⟩
    · exact .inl (wave_states.mpr (.inl ⟨x,hx,here⟩))
    · exact .inr ⟨stop,y,wave_todo.mpr ⟨x,hx,hy⟩,eq,wait⟩

theorem wave_good (g : Good c root a) (fast h) : Good c root (wave fast h a) := by
  refine ⟨g.init,g.wave_more fast h g.base,?_,?_,?_,?_⟩
  · have ok := sweep_total (xs:=a.todo) (fast:=fast) (h:=h)
      (fun _ hx => (g.part fast h hx).total)
    simp [wave,Deck.join,ok,g.total]
  · intro s hs
    rcases wave_states.mp hs with ⟨x,hx,m⟩ | old
    · exact (g.part fast h hx).sound _ m
    · exact g.sound _ (List.mem_append_right _ old)
  · intro y hy
    obtain ⟨x,hx,m⟩ := wave_todo.mp hy
    exact (g.part fast h hx).regular _ m
  · intro s hs l t e
    by_cases before : s ∈ a.states
    · exact (g.wave_pass fast h before e).imp_right And.right
    · rcases wave_states.mp hs with ⟨x,hx,mem⟩ | old
      · rcases (g.part fast h hx).extra _ mem with rfl | freshChild
        · exact False.elim (before (todo_state hx))
        · exact .inr ⟨⟨s,none⟩,wave_todo.mpr ⟨x,hx,freshChild⟩,rfl,by simp [Pending]⟩
      · exact False.elim (before (List.mem_append_right _ old))

theorem pump_good (g : Good c root a) (fast h d) : Good c root (pump fast h d a) := by
  induction d generalizing a with
  | zero => exact g
  | succ _ ih => exact ih (g.wave_good fast h)

theorem pump_more (g : Good c root a) (fast h d) : a.states ⊆ (pump fast h d a).states := by
  induction d generalizing a with
  | zero => exact List.Subset.refl _
  | succ _ ih => exact List.Subset.trans (g.wave_more fast h) (ih (g.wave_good fast h))

private theorem complete_at (g : Good c root a) {s h t d}
    (hs : s ∈ a.states) (w : Witness h s t d) : t ∈ (pump false h d a).states := by
  obtain ⟨ls,len,replayed,exactHit⟩ := w
  induction ls generalizing a s d with
  | nil =>
    cases replayed
    exact g.pump_more false h d hs
  | cons l ls ih =>
    have fit := fits_of_replay replayed exactHit
    cases d with
    | zero => simp at len
    | succ d =>
      cases e : step Round.program s l with
      | error _ => simp [replay,e,Except.bind] at replayed
      | ok u =>
        simp only [replay,e,Except.bind] at replayed
        have arrived : u ∈ (wave false h a).states := by
          rcases g.wave_pass false h hs e with mem | ⟨bad,_⟩
          · exact mem
          · simp [fit] at bad
        exact ih (g.wave_good false h) arrived (by simpa using len) replayed

theorem complete (g : Good c root a) {h t d} (w : Witness h root t d) :
    t ∈ (pump false h d a).states :=
  g.complete_at g.base w

end Good

end Joint.Frontier
