import Space.SafetyEval

namespace Rule.Space.Safety
open Machine

def Covers (σ : Schema) (r : Row) :=
  ∀ k f, σ.find? (·.name == k) = some f → ∃ x, r.lookup k = some x ∧ Typed x f.ty

def Complete (σ : Schema) (s : Snapshot) :=
  Covers σ s.now ∧ Covers σ s.frozen ∧ ∀ old ∈ s.past, Covers σ old

theorem permission {σ pt w k t} (h : grant σ pt w k = some t) :
    ∃ f, σ.find? (·.name == k) = some f ∧ t = if w == .past then .many .seq f.ty else f.ty := by
  unfold grant at h
  cases eq : σ.find? (·.name == k) with
  | none => rw [eq] at h; contradiction
  | some f =>
    rw [eq] at h
    by_cases e : (pt,w) ∈ f.read
    · simp [guard,e,failure] at h
      exact ⟨f,rfl,by simpa using h.symm⟩
    · simp [guard,e,failure] at h

theorem writable {σ pt k t} (h : allow σ pt k = some t) :
    ∃ f, σ.find? (·.name == k) = some f ∧ t = f.ty := by
  unfold allow at h
  cases eq : σ.find? (·.name == k) with
  | none => rw [eq] at h; contradiction
  | some f =>
    rw [eq] at h
    by_cases e : pt ∈ f.write
    · simp [guard,e,failure] at h
      exact ⟨f,rfl,by simpa using h.symm⟩
    · simp [guard,e,failure] at h

theorem visible_lookup {σ pt w k t} (h : grant σ pt w k = some t) (r : Row) :
    (visibleRow σ pt w r).lookup k = r.lookup k := by
  unfold visibleRow
  induction r with
  | nil => rfl
  | cons v r ih =>
    rcases v with ⟨j,x⟩
    by_cases ne : k = j
    · subst j; simp [List.lookup_cons,h]
    · have miss : (k == j) = false := by simp [ne]
      by_cases e : (grant σ pt w j).isSome <;> simp [List.lookup_cons,e,miss,ih]

private theorem type_lookup {σ : Schema} {k f} (p : String → Bool)
    (hit : σ.find? (·.name == k) = some f) (ok : p k = true) :
    ((σ.filter fun d => p d.name).map fun d => (d.name,d.ty)).lookup k = some f.ty := by
  induction σ with
  | nil => contradiction
  | cons d σ ih =>
    by_cases key : d.name = k
    · subst k
      simp [List.find?_cons] at hit
      subst f
      simp [ok]
    · have miss : (k == d.name) = false := by simp [Ne.symm key]
      simp [List.find?_cons,key] at hit
      by_cases e : p d.name <;> simp [List.lookup_cons,e,miss,ih hit]

theorem map_typed {α : Type} {f : α → Result V} {xs : List α} {t}
    (ok : ∀ a ∈ xs, Returns (f a) t) :
    ∃ ys, xs.mapM f = .ok ys ∧ Elements ys t := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp [Elements]⟩
  | cons a xs ih =>
    obtain ⟨v,e,h⟩ := ok a (by simp)
    obtain ⟨ys,g,k⟩ := ih (fun x hx => ok x (by simp [hx]))
    refine ⟨v::ys,by rw [List.mapM_cons,e,g]; rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact h
    · exact k _ hm

theorem complete_reads {σ s} (h : Complete σ s) (pt) :
    Readable σ pt (restrict σ pt s) := by
  intro w k t granted
  obtain ⟨f,found,ty⟩ := permission granted
  cases w with
  | now =>
    obtain ⟨x,look,ok⟩ := h.1 _ _ found
    simp only [readAt,restrict,visible_lookup granted,look,ty]
    exact ⟨_,rfl,ok⟩
  | frozen =>
    obtain ⟨x,look,ok⟩ := h.2.1 _ _ found
    simp only [readAt,restrict,visible_lookup granted,look,ty]
    exact ⟨_,rfl,ok⟩
  | past =>
    have visible := type_lookup (fun name => (grant σ pt .past name).isSome) found
      (by simp [granted])
    let read := fun row : Row => need ("缺历史字段 " ++ k) (row.lookup k)
    have past : ∀ r ∈ s.past.map (visibleRow σ pt .past), Returns (read r) f.ty := by
      intro r mem
      obtain ⟨old,member,rfl⟩ := List.mem_map.mp mem
      obtain ⟨x,look,ok⟩ := h.2.2 _ member _ _ found
      unfold read
      rw [visible_lookup granted,look]
      exact ⟨x,rfl,ok⟩
    obtain ⟨ys,run,items⟩ := map_typed past
    unfold read at run
    simp only [readAt,restrict,visible,run,ty]
    exact ⟨_,rfl,valid_seq items⟩

theorem put_complete {σ pt s k v u} (full : Complete σ s) (edge : put σ pt s k v = .ok u) :
    Complete σ u := by
  obtain ⟨allowed,good,after,frozen,past,_,same⟩ := put_scope edge
  obtain ⟨field,found,ty⟩ := writable allowed
  refine ⟨?_,frozen ▸ full.2.1,?_⟩
  · intro j f hit
    by_cases eq : j = k
    · subst j; rw [found] at hit; cases hit
      exact ⟨v,after,ty,good⟩
    · rw [same j eq]
      exact full.1 _ _ hit
  · rw [past]
    exact full.2.2

def Installable (σ : Schema) (pt : Nat) (xs : Row) :=
  (xs.map Prod.fst).Nodup ∧ ∀ k v, (k,v) ∈ xs → allow σ pt k = some v.ty ∧ v.valid = true

theorem install_total {σ pt s xs} (full : Complete σ s) (ok : Installable σ pt xs) :
    ∃ u, install σ pt s xs = .ok u ∧ Complete σ u := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,full⟩
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok.1
    have permitted := ok.2 k v (by simp)
    have putOk : put σ pt s k v = .ok {s with now := overwrite s.now k v} := if_pos permitted
    obtain ⟨u,e,q⟩ := ih (put_complete full putOk)
      ⟨tail,fun j w hw => ok.2 j w (by simp [hw])⟩
    exact ⟨u,by simp [install,fresh,putOk,e],q⟩

end Rule.Space.Safety
