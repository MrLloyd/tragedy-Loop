import Space.SafetyGuard

namespace Rule.Space.Safety
open Control Machine Cost

/-- 出口必须唯一，且其续点或胜者信息足以推进。 -/
def ExitReady (p : Program) (s : State) (n : Node) (env : Row) (tail : List Work) :=
  ∃ g out, exits p s n env = [(g,out)] ∧ CanLeave p s n env tail out

/-- 检查每个真实输入所要求的出口。类型定理独立给出 bindValues 的存在性。 -/
def TotalChoices (p : Program) (s : State) (n : Node) (env : Row) (tail : List Work)
    (dom : Domain V) (binding : Bindings) :=
  ∀ row ∈ dom.enumerate, ∀ extra ∈ (bindValues binding row).toOption,
    ExitReady p s n (extra ++ env) tail

/-- 动态义务只约束守卫、域的基数、决策者、出口和尾栈。
    offer_total 和 Admitted 分别证明每个待检查的选项确实有值。 -/
def Ready (p : Program) (s : State) :=
  ∃ f tail n, s.pc = .live (.run f) tail ∧ guards p s f = [n] ∧
    ∀ offer ∈ (bindOffer p.library (restrict p.schema n.point (snapshot s)) f.env n.offer).toOption,
      offer.1 ≠ .pick [] ∧ 0 < offer.2.1.card ∧
      TotalChoices p s n f.env tail offer.2.1 offer.2.2

theorem execute_total {p s n layout} (checked : Checked p n.node layout)
    (full : Complete p.schema (snapshot s)) (admitted : Admitted n.dom n.binding layout)
    (all : TotalChoices p s n.node n.env n.tail n.dom n.binding)
    (l : Label) (member : l ∈ n.labels) :
    ∃ u, execute p s n l = .ok u := by
  have rows := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff n l).mpr member)).2
  obtain ⟨extra,bound,fits⟩ := admitted l.values rows
  have fit := fits n.env
  obtain ⟨g,out,branch,can⟩ := all l.values rows extra (by rw [bound]; rfl)
  have hit : (g,out) ∈ n.node.effect.exits :=
    (List.mem_filter.mp (show (g,out) ∈ exits p s n.node (extra ++ n.env) from
      by rw [branch]; simp)).1
  have filtered := exit_matches checked full fit
  rw [branch] at filtered
  obtain ⟨pc,landed⟩ := transfer_total checked full fit (checked.exits.2 g out hit).2 can
  obtain ⟨raw,u,patch,typed,complete⟩ := patch_total checked full fit
  obtain ⟨v,ms,pub,messagesOK⟩ := publish_total checked complete typed
  refine ⟨record s l ms u.now pc,?_⟩
  simp only [Bind.bind,Except.bind] at filtered
  simp only [execute,bound,patch,filtered,Machine.unique,landed,pub,messagesOK,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem generated {p s} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (ready : Ready p s) :
    ∃ n, normalize p s = .ok (some n) ∧ 0 < n.dom.card ∧
      ∀ l ∈ n.labels, ∃ u, execute p s n l = .ok u := by
  obtain ⟨f,tail,node,pc,guard,all⟩ := ready
  have nodes : node ∈ p.nodes := (List.mem_filter.mp (List.mem_filter.mp
    (show node ∈ guards p s f from by rw [guard]; simp)).1).1
  obtain ⟨layout,checked⟩ := verify_checked verified nodes
  obtain ⟨mode,dom,binding,offered,admitted⟩ := offer_total checked full f.env
  obtain ⟨eligible,pos,choices⟩ := all (mode,dom,binding) (by rw [offered]; rfl)
  have active := guard_matches verified full f
  rw [guard] at active
  obtain ⟨v,group,talk,seatsOK⟩ := seat_values checked full f.env checked.discussion
  have good : (mode == .pick []) = false := by simp [show mode ≠ .pick [] from eligible]
  have nonempty : (dom.nth? 0).isNone = false := by
    have positive : 0 < dom.card := pos
    exact Bool.eq_false_iff.mpr (fun h => Nat.not_le_of_gt positive
      ((Domain.nth_none_iff dom 0).mp (Option.isNone_iff_eq_none.mp h)))
  let n : Normal := ⟨mode,group,dom,binding,node,f.env,tail⟩
  refine ⟨n,?_,pos,execute_total checked full admitted choices⟩
  have resolves : resolve p s f tail = .ok n := by
    simp only [Bind.bind,Except.bind] at active
    simp only [resolve,active,Machine.unique,talk,seatsOK,offered,good,nonempty,n,
      Bool.false_eq_true,if_false,Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp only [normalize,pc,resolves,Except.map]

def Progress (p : Program) (s : State) :=
  ∃ ls, enabled p s = .ok ls ∧ ls ≠ [] ∧
    ∀ l, l ∈ ls ↔ ∃ u, step p s l = .ok u

theorem step_progress {p s} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (ready : Ready p s) : Progress p s := by
  obtain ⟨n,h,pos,run⟩ := generated verified full ready
  have offered : enabled p s = .ok n.labels := by simp [enabled,h,Except.map]
  refine ⟨n.labels,offered,?_,?_⟩
  · have size : n.labels.length = n.dom.card := by simp [Normal.labels,Domain.card_eq]
    intro empty
    rw [← size,empty] at pos
    contradiction
  · intro l
    constructor
    · intro mem
      obtain ⟨u,e⟩ := run l mem
      exact ⟨u,edge_iff.mpr ⟨n,h,mem,e⟩⟩
    · rintro ⟨u,e⟩
      obtain ⟨m,eq,mem,_⟩ := edge_iff.mp e
      rw [h] at eq
      cases eq
      exact mem

theorem from_reach {p s t} (verified : verify p = .ok ())
    (initial : Complete p.schema (snapshot s)) (reach : Reach p s t)
    (ready : Ready p t) : Progress p t :=
  step_progress verified (reach_complete initial reach) ready

end Rule.Space.Safety
