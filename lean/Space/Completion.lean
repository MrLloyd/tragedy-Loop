import Space.Tail

namespace Rule.Space.Registry

variable {κ α β : Type} [DecidableEq κ]

/-- 所有来源先完成登记，再同时触发。单个信号也经过同一条路径。 -/
def finish (b : Registry κ α) (exit : Exit β) (tails : List (Tail κ α)) :
    Option (Returns κ α) := do
  let r ← b.sweep exit.cut tails
  let (new,q) ← r.book.collect r.signals
  return ⟨r.pending,new,q⟩

omit [DecidableEq κ] in
theorem collect_subset {b q : Registry κ α} {ss out : List (Signal κ α)}
    [DecidableEq κ] (e : b.collect ss = some (out,q)) : out ⊆ ss := by
  induction ss generalizing b out with
  | nil => cases e; simp
  | cons s ss ih =>
    cases ha : b.register s with
    | none => simp [collect,ha] at e
    | some pair =>
      obtain ⟨xs,r⟩ := pair
      cases hs : r.collect ss with
      | none => simp [collect,ha,hs] at e
      | some pair =>
        obtain ⟨ys,t⟩ := pair
        simp only [collect,ha,hs,Option.bind_eq_bind,Option.bind,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        intro x hx
        rcases List.mem_append.mp hx with left|right
        · unfold register at ha
          split at ha
          · contradiction
          split at ha <;> cases ha
          · contradiction
          · simp at left; simp [left]
        · exact List.mem_cons_of_mem _ (ih hs right)

theorem finish_good {b : Registry κ α} (exit : Exit β) (tails : List (Tail κ α)) (h : b.Good)
    (valid : ∀ s ∈ tails, s.src < b.next) :
    ∃ r, b.finish exit tails = some r ∧ b.Kept r ∧
      (r.signals.map Signal.token).Nodup ∧
      (∀ s ∈ r.signals, s.token ∈ r.book.marked ∧ s.token ∉ b.marked) := by
  obtain ⟨a,ha,ka⟩ := sweep_good exit.cut tails h valid
  have src : ∀ s ∈ a.signals, s.src < a.book.next := by
    intro s hs
    exact ka.good.closed _ (ka.completed s hs)
  obtain ⟨out,q,hq⟩ := collect_progress ka.good a.signals src
  obtain ⟨good,n,t,closed,tasks,marked,seen,_⟩ := collected ka.good hq
  obtain ⟨nd,fresh⟩ := collected_once ka.good hq
  have sub := collect_subset hq
  refine ⟨⟨a.pending,out,q⟩,by simp [finish,ha,hq],⟨good,n.trans ka.next,t.trans ka.now,
    tasks.trans ka.delays,?_,ka.pending,fun _ hx => marked (ka.marked hx),?_⟩,nd,?_⟩
  · exact fun _ hx => closed.symm ▸ ka.closed hx
  · intro s hs
    exact closed.symm ▸ ka.completed s (sub hs)
  · exact fun s hs => ⟨seen s (sub hs),fun old => fresh s hs (ka.marked old)⟩

theorem inline_one {b : Registry κ α} (exit : Exit β) (i : Nat) (k : κ) (addr : Addr α)
    (src : i < b.next) (unused : i ∉ b.closed.map Prod.fst) (new : (i,k) ∉ b.marked) :
    b.finish exit [⟨i,[],[(k,addr)]⟩] =
      some ⟨[],[⟨i,k,addr⟩],{b with closed := (i,.complete)::b.closed,
                                     marked := (i,k)::b.marked}⟩ := by
  simp [finish,sweep,resume,unused,Nat.not_le_of_gt src,Tail.signals,sealSource,
    collect,register,Signal.token,new]

theorem cut_no_completion {b : Registry κ α} (exit : Exit β) (s : Tail κ α)
    (cut : exit.cut = true) (src : s.src < b.next) (unused : s.src ∉ b.closed.map Prod.fst)
    (more : s.rest ≠ []) :
    b.finish exit [s] = some ⟨[],[],b.sealSource s.src .interrupted⟩ := by
  simp [finish,sweep,cut,interrupted b s src unused more,collect]

end Rule.Space.Registry
