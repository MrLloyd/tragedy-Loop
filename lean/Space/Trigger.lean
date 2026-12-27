import Space.Clock
namespace Rule.Space

/-- 同一来源的一次触发实例由原式与持有者等数据组成键。 -/
structure Signal (κ α : Type) where
  src : Nat
  key : κ
  job : Addr α
  deriving Repr, DecidableEq

def Signal.token (s : Signal κ α) : Nat × κ := (s.src,s.key)

structure Tail (κ α : Type) where
  src : Nat
  rest : List (Addr α)
  after : List (κ × Addr α)
  deriving Repr, DecidableEq

def Tail.signals (s : Tail κ α) : List (Signal κ α) :=
  s.after.map (fun (key,job) => ⟨s.src,key,job⟩)

namespace Registry
variable {κ α : Type} [DecidableEq κ]

/-- 标记先写入，同一键的再次触发不会再排入。静态声明按实例键唯一。 -/
def register (b : Registry κ α) (s : Signal κ α) :
    Option (List (Signal κ α) × Registry κ α) :=
  if s.src ≥ b.next then none
  else if s.token ∈ b.marked then some ([],b)
  else some ([s],{b with marked := s.token::b.marked})

theorem registered {b q : Registry κ α} {s : Signal κ α} {out : List (Signal κ α)}
    (h : b.Good) (e : b.register s = some (out,q)) :
    q.Good ∧ q.next = b.next ∧ q.now = b.now ∧ q.closed = b.closed ∧
    q.agenda = b.agenda ∧ s.token ∈ q.marked ∧ b.marked ⊆ q.marked ∧
    (out = [s] ↔ s.token ∉ b.marked) := by
  unfold register at e
  split at e
  · contradiction
  rename_i valid
  split at e
  · rename_i hit
    cases e
    exact ⟨h,rfl,rfl,rfl,rfl,hit,List.Subset.refl _,by simp [hit]⟩
  · rename_i fresh
    cases e
    refine ⟨⟨h.agenda,?_,List.nodup_cons.mpr ⟨fresh,h.unique⟩,h.closed,h.once⟩,
      rfl,rfl,rfl,rfl,by simp,by simp,by simp [fresh]⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Nat.lt_of_not_ge valid
    · exact h.marked _ hp

def collect (b : Registry κ α) : List (Signal κ α) →
    Option (List (Signal κ α) × Registry κ α)
  | [] => some ([],b)
  | s::ss => do
    let (xs,q) ← b.register s
    let (ys,r) ← q.collect ss
    return (xs ++ ys,r)

theorem collected {ss out : List (Signal κ α)} {b q : Registry κ α}
    (h : b.Good) (e : b.collect ss = some (out,q)) :
    q.Good ∧ q.next = b.next ∧ q.now = b.now ∧ q.closed = b.closed ∧
    q.agenda = b.agenda ∧ b.marked ⊆ q.marked ∧
    (∀ s ∈ ss, s.token ∈ q.marked) ∧ q.marked.Perm ((out.map Signal.token) ++ b.marked) := by
  induction ss generalizing b out with
  | nil =>
    cases e
    exact ⟨h,rfl,rfl,rfl,rfl,List.Subset.refl _,by simp,.refl _⟩
  | cons a ss ih =>
    cases ha : b.register a with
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
        obtain ⟨hr,rn,rt,rc,ra,hit,sub,_⟩ := registered h ha
        obtain ⟨ht,tn,tt,tc,ta,sub',marked,perm⟩ := ih hr hs
        refine ⟨ht,tn.trans rn,tt.trans rt,tc.trans rc,ta.trans ra,fun _ hx => sub' (sub hx),?_,?_⟩
        · intro s hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact sub' hit
          · exact marked _ hm
        · unfold register at ha
          split at ha
          · contradiction
          split at ha
          · cases ha
            exact perm
          · cases ha
            simp only [List.singleton_append,List.map_cons,List.cons_append]
            exact perm.trans (List.perm_middle ..)

theorem collected_once {ss out : List (Signal κ α)} {b q : Registry κ α}
    (h : b.Good) (e : b.collect ss = some (out,q)) :
    (out.map Signal.token).Nodup ∧ ∀ s ∈ out, s.token ∉ b.marked := by
  obtain ⟨g,_,_,_,_,_,_,perm⟩ := collected h e
  have good := perm.nodup_iff.mp g.unique
  obtain ⟨new,_,diff⟩ := List.pairwise_append.mp good
  exact ⟨new,fun s hs hm => diff s.token (List.mem_map_of_mem hs) s.token hm rfl⟩

theorem collect_progress {b : Registry κ α} (h : b.Good) (ss : List (Signal κ α))
    (src : ∀ s ∈ ss, s.src < b.next) : ∃ out q, b.collect ss = some (out,q) := by
  induction ss generalizing b with
  | nil => exact ⟨_,_,rfl⟩
  | cons s ss ih =>
    have hs := src s (by simp)
    obtain ⟨xs,r,ha⟩ : ∃ xs r, b.register s = some (xs,r) := by
      unfold register
      rw [if_neg (Nat.not_le_of_gt hs)]
      split <;> exact ⟨_,_,rfl⟩
    obtain ⟨hr,rn,_⟩ := registered h ha
    obtain ⟨ys,t,ht⟩ := ih hr (by rw [rn]; exact fun z hz => src z (by simp [hz]))
    exact ⟨xs ++ ys,t,by simp [collect,ha,ht]⟩

end Registry
end Rule.Space
