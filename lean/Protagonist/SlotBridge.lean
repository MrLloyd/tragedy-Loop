import Protagonist.SlotRelation

namespace Joint.SlotBridge
open Rule SlotRelation Support

theorem bindOK {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem mapped {α β : Type} [Inhabited β] {f : α → Result β} {as : List α} {bs : List β}
    (h : as.mapM f = .ok bs) :
    bs = as.map (fun a => (f a).toOption.getD default) := by
  induction as generalizing bs with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [List.mapM_cons, bindOK] at h
    obtain ⟨b,hb,h⟩ := h
    rw [bindOK] at h
    obtain ⟨ys,hy,h⟩ := h
    cases h
    rw [List.map_cons,hb,← ih hy]
    rfl

def fetch (ps : List (String × Slot)) (a : String) :=
  Formal.required (ps.lookup a) "缺卡"

theorem load_data {r : Row} {g : Input} {xs : List Slot}
    (h : Formal.load r allowAll = .ok (g,xs)) :
    g.allowed = allowAll ∧ ∃ ps, Formal.values r = .ok ps ∧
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

/-- 外袋求值比较完整 V，内层来源序列也必须逐位相同。 -/
theorem compared {t : Ty} {us vs : List V} {ys zs : List Slot}
    (eq : Binary.apply .eq (.pack .bag t us) (.pack .bag t vs) = .ok (.b true))
    (a : us.mapM Make.slot = .ok ys) (b : vs.mapM Make.slot = .ok zs) :
    ys.Perm zs := by
  have h : V.pack .bag t us = V.pack .bag t vs := by
    simpa [Binary.apply] using eq
  have k := (V.many.inj h).2.2
  simp only [arrange] at k
  have p : us.Perm vs := (List.mergeSort_perm us _).symm.trans
    ((List.Perm.of_eq k).trans (List.mergeSort_perm vs _))
  rw [mapped a,mapped b]
  exact p.map _

def value (ps : List (String × Slot)) (a : String) :=
  (fetch ps a).toOption.getD default

theorem lookup_mem {ps : List (String × Slot)} {a : String} {s : Slot}
    (nd : (ps.map Prod.fst).Nodup) (mem : (a,s) ∈ ps) :
    ps.lookup a = some s := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with e|m
    · subst q; simp
    · have ne : a ≠ q.1 := fun h => n (h ▸ List.mem_map_of_mem (f := Prod.fst) m)
      have hn : (a == q.1) = false := by simp [ne]
      cases q; rw [List.lookup_cons,hn]; exact ih d m

theorem reorder {g : Input} {ps : List (String × Slot)} {xs : List Slot}
    (nd : g.cards.Nodup) (names : ps.map Prod.fst = g.cards)
    (read : g.sorted.mapM (fun a => fetch ps a.1) = .ok xs) :
    xs.Perm (ps.map Prod.snd) := by
  have p := g.order.map (value ps)
  rw [← names] at p nd
  have q : (ps.map Prod.fst).map (value ps) = ps.map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨a,s⟩ m
    change value ps a = s
    simp [value,fetch,lookup_mem nd m,Formal.required,Except.toOption]
  rw [q,List.map_map] at p
  rw [mapped read]
  exact p

theorem permits_all {g : Input} (a : g.allowed = allowAll) (ns : List String)
    (xs : List Slot) (len : xs.length = ns.length) : g.permits ns xs = true := by
  induction ns generalizing xs with
  | nil => simp at len; subst xs; rfl
  | cons n ns ih =>
    cases xs with
    | nil => contradiction
    | cons s xs => simp [Input.permits,a,allowAll,ih xs (Nat.succ.inj len)]

theorem read_size {r : Row} {g : Input} {xs : List Slot}
    (h : Formal.load r allowAll = .ok (g,xs)) :
    xs.length = g.cards.length ∧ g.permits (g.sorted.map Prod.fst) xs = true := by
  obtain ⟨a,_,_,_,read,_⟩ := load_data h
  have k : xs.length = (g.sorted.map Prod.fst).length := by simp [mapped read]
  exact ⟨k.trans g.order.length_eq,permits_all a _ _ k⟩

theorem uniq_sub (vs : List V) : (Space.uniq vs).Sublist vs := by
  induction vs with
  | nil => exact .slnil
  | cons a vs ih => exact (List.filter_sublist.trans ih).cons₂ a

/-- F2.角色中 distinctSeq 的两个长度，卡键必须来自同一 F1.A。 -/
def Distinct (r : Row) (g : Input) :=
  let vs := g.names.map (V.key "卡")
  Formal.read r "F1.A" = .ok (.many .seq Casting.cardT vs) ∧
    Binary.apply .eq (.n vs.length)
      (.n (arrange .set (fun a b : V => decide ((Lean.toJson a).compress ≤
        (Lean.toJson b).compress)) vs).length) = .ok (.b true)

theorem distinct_cards {g : Input} {r : Row} (h : Distinct r g) : g.cards.Nodup := by
  let vs := g.names.map (V.key "卡")
  let le := fun a b : V => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress)
  have len : vs.length = (Space.uniq (vs.mergeSort le)).length := by
    simpa [Binary.apply,arrange,vs,le] using h.2
  have perm := List.mergeSort_perm vs le
  have eq := (uniq_sub (vs.mergeSort le)).eq_of_length (len.symm.trans perm.length_eq.symm)
  have nd := Space.nodup_uniq (vs.mergeSort le)
  rw [eq] at nd
  have keys := perm.nodup nd
  have names : g.names.Nodup := by
    unfold vs at keys
    rw [List.Nodup, List.pairwise_map] at keys
    exact keys.imp (fun ne e => ne (congrArg _ e))
  exact names.filter _

/-- 抽取正式获配比较前的左列，保留槽表绑定。 -/
def allocationRows : E :=
  let a := Casting.v "分配卡"
  let r := Casting.faceOf a
  .bind "槽表" Casting.slots (Casting.flat "分配卡" Casting.roster Casting.slotT
    (.cond (Casting.both (Casting.ordinary a) (Casting.neg r Casting.common))
      (.one .seq (r.pair (Casting.source a))) (.empty .seq Casting.slotT)))

theorem allocation_shape :
    ∃ guard rows, Casting.allocationOK = .bind "槽表" Casting.slots
      (Casting.both guard ((Casting.mask rows).eq (Casting.mask (Casting.v "槽表")))) ∧
      allocationRows = .bind "槽表" Casting.slots rows := by
  exact ⟨_,_,rfl,rfl⟩

def readRows (r : Row) :=
  let lib := Casting.pureDef "左列" (Casting.seqT Casting.slotT) allocationRows :: Casting.library
  query Casting.schema 0 lib ⟨r,[],[],[]⟩ "左列" (.b true)

/-- 获配内部的非平民行与两个正式读点的对应仍需由调用者给出。 -/
def Evidence (r : Row) : Prop :=
  ∃ ps us vs, Formal.values r = .ok ps ∧
    Formal.read r "F2.槽" = .ok (.many .seq Casting.slotT vs) ∧
    readRows r = .ok (.many .seq Casting.slotT us) ∧
    us.mapM Make.slot = .ok (filled (ps.map Prod.snd)) ∧
    Binary.apply .eq (.pack .bag Casting.slotT us) (.pack .bag Casting.slotT vs) = .ok (.b true)

theorem bridge {r : Row} {g : Input} {xs : List Slot}
    (read : Formal.load r allowAll = .ok (g,xs)) (nd : Distinct r g)
    (ev : Evidence r) : Bridge g xs := by
  obtain ⟨_,ps,v,n,f,t,vs,s,d⟩ := load_data read
  obtain ⟨qs,us,ws,w,z,_,u,eq⟩ := ev
  rw [v] at w
  cases w
  rw [s] at z
  cases z
  have p : (filled xs).Perm g.p.slots :=
    ((reorder (distinct_cards nd) n f).filter _).trans (compared eq u d)
  have clean : filled g.p.slots = g.p.slots := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact (List.mem_filter.mp (p.symm.subset ha)).2
  exact ⟨clean,(read_size read).1,p,(read_size read).2⟩

theorem support {b : Block} {i : Nat} {p : Path} {e : Domain} {g : Input} {xs : List Slot}
    (hp : b.paths[i]? = some p) (he : e ∈ ObservationLayer.product b.external)
    (hc : p.effective = .fixed g (some xs))
    (raw : fromRaw p.raw allowAll = .ok (g,xs))
    (ev : ∀ j r, Lean.Json.parse p.raw = .ok j → Casting.decode j = .ok r →
      Casting.Valid r → Formal.load r allowAll = .ok (g,xs) → Distinct r g ∧ Evidence r)
    (n x y : Nat) :
    g.exactTest xs = true ∧
    (let (d,rs) := SlotRelation.generate b n
     row b i e ⊆ (resume rs (pump rs d rs x) y).branch.domain) := by
  obtain ⟨j,jp,r,⟨dec,v⟩,_,_,h⟩ := (formal_iff _ _).mp raw
  obtain ⟨nd,proof⟩ := ev j r jp dec v h
  have ok := bridge h nd proof
  exact ⟨(bag_iff _ _ ok.1).mpr ok.2,(formal_pause hp he hc raw ok n x y).2⟩

theorem unrestricted (q : Query) (h : (gainsOf q).isEmpty = true) :
    restrictSlots q = allowAll := by simp [restrictSlots,h]

theorem restricted (q : Query) (h : (gainsOf q).isEmpty = false)
    (name : String) (back : Option String) :
    restrictSlots q "FS.R3" ["FS.R6"] name master back =
      (inference q).domain.contains (master,name) := by
  simp [restrictSlots,h]

end Joint.SlotBridge

