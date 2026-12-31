import Protagonist.FrontierProof

/-! 有限层反取只对实际可达的投影成立。闭口停支和仍可扩展的层末前缀分开。 -/
namespace Joint.Interval
open Rule Machine Control Rule.Space

variable {h : Target} {s t : State} {c : Lean.Json} {n : Normal}

theorem scan_sound {d test i k}
    (bound : i + k ≤ Domain.card d) (yes : scan d test i k = true) :
    ∃ vs ∈ d.enumerate, test vs = true := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    have inside : i < d.enumerate.length := by rw [← Domain.card_eq]; omega
    rw [scan,Domain.nth_eq,List.getElem?_eq_getElem inside] at yes
    simp only at yes
    split at yes
    · exact ⟨_,List.getElem_mem inside,by assumption⟩
    · exact ih (by omega) yes

theorem ordered_iff {h p a d test} :
    ordered h p a d test = true ↔ ∃ vs ∈ d.enumerate, test vs = true := by
  refine ⟨?_,fun ⟨_,m,e⟩ => ordered_mem m e⟩
  simp only [ordered,Bool.or_eq_true]
  rintro (first | all)
  · split at first
    · obtain ⟨v,m,pass⟩ := scan_sound (by simp) (Bool.and_eq_true_iff.mp first).2
      exact ⟨v,m,(Bool.and_eq_true_iff.mp pass).2⟩
    · contradiction
  · exact scan_sound (by simp) all

theorem from_value (reach : GameReach c s)
    (normal : normalize Round.program s = .ok (some n)) {vs}
    (mem : vs ∈ n.dom.enumerate) :
    ∃ t, step Round.program s ⟨n.mode,vs⟩ = .ok t ∧
      execute Round.program s n ⟨n.mode,vs⟩ = .ok t := by
  have live : outcome s = none := by
    unfold outcome
    split
    · rename_i eq
      simp [normalize,eq] at normal
    · rfl
  obtain ⟨ls,ok,_,legal⟩ := (reachable_modes _ _ reach live).1
  have eq : n.labels = ls := by simpa [enabled,normal,Except.map] using ok
  obtain ⟨u,e⟩ := (legal ⟨n.mode,vs⟩).mp (by
    rw [← eq]; exact List.mem_map.mpr ⟨vs,mem,rfl⟩)
  obtain ⟨m,ne,_,ex⟩ := edge_iff.mp e
  rw [normal] at ne
  cases ne
  exact ⟨_,e,ex⟩

theorem forced_mem {d vs} (eq : forced d = some vs) : vs ∈ d.enumerate := by
  unfold forced at eq
  split at eq
  · contradiction
  · rw [Domain.nth_eq] at eq
    exact List.mem_of_getElem? eq

theorem live_offer (reach : GameReach c s) (live : outcome s = none) :
    ∃ f tail n, s.pc = .live (.run f) tail ∧
      normalize Round.program s = .ok (some n) ∧
      resolve Round.program s f tail = .ok n := by
  obtain ⟨_,_,edge⟩ := reachable_progress _ _ reach live
  obtain ⟨n,ne,_,_⟩ := edge_iff.mp edge
  have normal := ne
  unfold normalize at ne
  split at ne <;> try (simp at ne; done)
  rename_i f tail eq
  refine ⟨f,tail,n,eq,normal,?_⟩
  cases r : resolve Round.program s f tail <;> simp [r,Except.map] at ne
  exact congrArg Except.ok ne

theorem back_branch (reach : GameReach c s) (k : Nat) (fit : fits h s = true)
    (miss : exactView h s ≠ true) (ok : back h (k+1) (projectAt h s) = true) :
    ∃ l t, step Round.program s l = .ok t ∧ back h k (projectAt h t) = true := by
  have fi : compatible h (projectAt h s) = true := fit
  have mi : stop h (projectAt h s) ≠ true := miss
  rw [back,fi] at ok
  simp only [Bool.not_true,Bool.false_eq_true,mi,↓reduceIte] at ok
  have live : outcome s = none := by
    unfold outcome
    split
    · rename_i eq
      have pc : (projectAt h s).pc = _ := eq
      simp [pc] at ok
    · rfl
  obtain ⟨f,tail,n,pos,normal,r⟩ := live_offer reach live
  have pc : (projectAt h s).pc = .live (.run f) tail := pos
  simp only [pc,demand_of_resolve h r] at ok
  have get : ∃ vs ∈ n.dom.enumerate,
      extend h (projectAt h s) (input n) (back h k) vs = true := by
    split at ok
    · exact ⟨_,forced_mem (by assumption),ok⟩
    · obtain ⟨vs,m,pass⟩ := ordered_iff.mp ok
      exact ⟨vs,m,(Bool.and_eq_true_iff.mp pass).2⟩
  obtain ⟨vs,m,pass⟩ := get
  obtain ⟨u,e,ex⟩ := from_value reach normal m
  have l := link_of_execute h ex
  simp only at l
  exact ⟨_,u,e,by simpa only [extend,l] using pass⟩

def rawLimit (m cycles days cards extras nodes : Nat) :=
  let a := 2 * (days+1) * (cards+extras+3) * (nodes+1) + 2*cards + 3
  let b := 4 * (cycles+1) * 4 * (days+1) * (a+1)
  let j := 2 * (nodes+1) * (cards+3) + 2
  m + (m+1) * (b+1) * (j+1)

theorem strict_height (m l d r x n) : rawLimit m l d r x n < height m l d r x n := by
  unfold rawLimit height
  dsimp only
  rw [Nat.mul_assoc (m+1)]
  have widen (b j : Nat) :
      m+(m+1)*((b+1)*(j+1)) < (m+1)*((b+1)*(j+2)+2)+m+1 := by
    have inc : (m+1)*((b+1)*(j+1)) ≤ (m+1)*((b+1)*(j+2)+2) := Nat.mul_le_mul_left (m+1)
      (Nat.le_trans (Nat.mul_le_mul_left (b+1) (Nat.le_succ (j+1)))
        (Nat.le_add_right _ 2))
    omega
  apply widen

def remainingMessages (h : Target) (s : State) :=
  (h.map fun v => v.msgs.length - (visible s v.seat).length).sum

theorem actual_span (h : Target) (s : State) :
    span h (projectAt h s) =
      height (remainingMessages h s) (Invariant.nat s.now "loops") (Invariant.nat s.now "days")
        (Invariant.items s.now "roster").length (Invariant.items s.now "x").length
        Round.program.nodes.length := by
  have cols (r : Row) (k) :
      (match r.lookup k with | some (.many _ _ xs) => xs.length | _ => 0) =
        (Invariant.items r k).length := by
    unfold Invariant.items
    cases r.lookup k with
    | none => rfl
    | some v => cases v <;> rfl
  simp only [span,projectAt,snapshot,remainingMessages,Invariant.nat]
  congr 1 <;> first | exact cols s.now "roster" | exact cols s.now "x" | rfl

def Unfinished (h : Target) (k : Nat) (s : State) : Prop :=
  ∃ ls u, ls.length = k ∧ replay Round.program s ls = .ok u ∧
    fits h u = true ∧ outcome u = none

theorem back_fits {k} (ok : back h k (projectAt h s) = true) : fits h s = true := by
  cases k with
  | zero => exact (Bool.and_eq_true_iff.mp ok).1
  | succ k =>
    rw [back] at ok
    split at ok
    · contradiction
    · rename_i yes
      change compatible h (projectAt h s) = true
      simpa using yes

theorem back_sound (reach : GameReach c s) {k} (ok : back h k (projectAt h s) = true) :
    CanFinish h s ∨ Unfinished h k s := by
  have fit := back_fits ok
  induction k generalizing s with
  | zero =>
    by_cases hit : exactView h s = true
    · exact .inl ⟨[],s,rfl,hit⟩
    · refine .inr ⟨[],s,rfl,rfl,fit,?_⟩
      have last := (Bool.and_eq_true_iff.mp ok).2
      have live := (Bool.or_eq_true_iff.mp last).resolve_left hit
      unfold outcome
      split
      · rename_i e
        simp [ended,projectAt,e] at live
      · rfl
  | succ k ih =>
    by_cases hit : exactView h s = true
    · exact .inl ⟨[],s,rfl,hit⟩
    · obtain ⟨l,t,e,parent⟩ := back_branch reach k fit hit ok
      obtain ⟨root,init,r⟩ := reach
      rcases ih ⟨root,init,.extend r e⟩ parent (back_fits parent) with
        ⟨ls,u,run,hit⟩ | ⟨ls,u,len,run,ok,live⟩
      · exact .inl ⟨l::ls,u,by simp [replay,e,Except.bind,run],hit⟩
      · exact .inr ⟨l::ls,u,by simp [len],by simp [replay,e,Except.bind,run],ok,live⟩

theorem prefix_step {l} (e : step Round.program s l = .ok t) (fit : fits h t = true) :
    fits h s = true := by
  apply List.all_eq_true.mpr
  rintro ⟨v,k⟩ hv
  have col := of_decide_eq_true (List.all_eq_true.mp fit (v,k) hv)
  exact decide_eq_true ⟨(visible_step _ e).trans col.1,(group_step h k e).trans col.2⟩

theorem open_kept {k} (ok : Unfinished h k s) :
    back h k (projectAt h s) = true := by
  obtain ⟨ls,u,rfl,run,fit,live⟩ := ok
  induction ls generalizing s with
  | nil =>
    cases run
    apply Bool.and_eq_true_iff.mpr
    refine ⟨fit,Bool.or_eq_true_iff.mpr (.inr ?_)⟩
    cases e : u.pc <;> simp [projectAt,ended,outcome,e] at live ⊢
  | cons l ls ih =>
    cases e : step Round.program s l with
    | error => simp [replay,e,Except.bind] at run
    | ok t =>
      simp only [replay,e,Except.bind] at run
      have tail := ih run
      have post := back_fits tail
      have before : compatible h (projectAt h s) = true := prefix_step e post
      obtain ⟨n,normal,m,ex⟩ := edge_iff.mp e
      obtain ⟨vs,vm,rfl⟩ := List.mem_map.mp m
      rw [List.length_cons,back,before]
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
      split
      · rfl
      · unfold normalize at normal
        split at normal <;> try (simp at normal; done)
        rename_i f tail' eq
        have pc : (projectAt h s).pc = .live (.run f) tail' := eq
        cases r : resolve Round.program s f tail' <;> simp [r,Except.map] at normal
        subst n
        simp only [pc,demand_of_resolve h r]
        split
        · rename_i w choice
          have eqw := forced_value vm choice
          subst w
          exact extend_of_execute ex tail
        · exact anyChoice_of_execute vm ex post tail

theorem back_iff (reach : GameReach c s) (h : Target) (k : Nat) :
    back h k (projectAt h s) = true ↔ CanFinish h s ∨ Unfinished h k s :=
  ⟨back_sound reach, fun pass => pass.elim (back_necessary k) open_kept⟩

theorem keep_iff (reach : GameReach c s) {l}
    (normal : normalize Round.program s = .ok (some n)) (mem : l ∈ n.labels)
    (ex : execute Round.program s n l = .ok t) :
    keep h s n l.values = true ↔ CanFinish h t ∨ Unfinished h (span h (projectAt h t)) t := by
  obtain ⟨root,init,path⟩ := reach
  have live : GameReach c t := ⟨root,init,.extend path (edge_iff.mpr ⟨n,normal,mem,ex⟩)⟩
  simp only [keep,link_of_execute h ex,back_iff live]

end Joint.Interval

namespace Joint.Frontier
open Rule Machine

theorem complete_row {c s n t l h ls} (reach : GameReach c s)
    (normal : normalize Round.program s = .ok (some n)) (mem : l ∈ n.labels)
    (fresh : l ∉ ls) (ex : execute Round.program s n l = .ok t) :
    l ∈ remaining false h s n ls ↔ Interval.CanFinish h t ∨
      Interval.Unfinished h (Interval.span h (Interval.projectAt h t)) t := by
  rw [← Interval.keep_iff reach normal mem ex]
  obtain ⟨vs,m,rfl⟩ := List.mem_map.mp mem
  simp only [remaining,Space.mem_uniq,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro present
    obtain ⟨r,row,eq⟩ := List.mem_map.mp present
    cases eq
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp row).2).2
  · intro yes
    have ft : fits h t = true := by
      simp only [Interval.keep,Interval.link_of_execute h ex] at yes
      exact Interval.back_fits yes
    exact List.mem_map.mpr ⟨vs,List.mem_filter.mpr
      ⟨Action.rows_iff.mpr ⟨m,fresh,Action.keep_execute ex ft⟩,
       Bool.and_eq_true_iff.mpr ⟨(EffectSupport.exact_effect ex).mpr ft,yes⟩⟩,rfl⟩

theorem reuse_empty {c root a x h n ls} (g : Good c root a) (hx : x ∈ a.todo)
    (same : (x.tried == some h) = true) (rest : x.rest = some (n,ls)) :
    remaining true h x.state n ls = [] :=
  g.marked x hx h n ls (beq_iff_eq.mp same) rest

theorem repeat_batch {s h n ls parked} (mark : remaining true h s n ls = []) :
    batch true h s n ls parked = keep ⟨s,some ⟨n,ls,some h,parked⟩⟩ := by
  simp [batch,mark,holding,Deck.join,keep,edges]

end Joint.Frontier
