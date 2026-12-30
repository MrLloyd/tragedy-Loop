import Protagonist.SlotBridge

namespace Joint.JointRelation
open Rule Machine Support ObservationLayer

/-- 仅从观察层的有序原位置派生槽。参数化的图判据只用于固定表定理。 -/
structure Tables where
  obs : Block
  choose : Path → SlotRelation.Choice

def slotPath (f : Path → SlotRelation.Choice) (p : Path) : SlotRelation.Path :=
  ⟨p.source,p.slot,p.raw,if p.source = "U" then .unknown else f p⟩

def Tables.slots (t : Tables) : SlotRelation.Block :=
  ⟨t.obs.layer,t.obs.paths.map (slotPath t.choose),t.obs.external⟩

def Tables.rs (t : Tables) := [relation t.obs, SlotRelation.relation t.slots]
def Tables.plans (t : Tables) := [plan t.obs, SlotRelation.plan t.slots]
def Tables.seed (t : Tables) : Branch :=
  ⟨(initial t.obs).domain ++ (SlotRelation.initial t.slots).domain,[]⟩
def Tables.out (t : Tables) := (propagate t.rs t.seed).domain
def Tables.both (t : Tables) (i : Nat) :=
  accepted t.obs i = true ∧ SlotRelation.accepted t.slots i = true

def privateC (t : Tables) (i : Nat) :=
  (SlotRelation.indices t.slots).map (SlotRelation.part t.slots i)
def joined (t : Tables) (i : Nat) (e : Domain) :=
  row t.obs i e ++ privateC t i

variable {t : Tables} {i : Nat} {e : Domain}

theorem aligned_indices (t : Tables) : SlotRelation.indices t.slots = indices t.obs := by
  simp [SlotRelation.indices,Tables.slots,indices]

theorem separate (a b : String) (x y : Char) (ne : x ≠ y)
    (h : String.mk [x] ++ a = String.mk [y] ++ b) : False :=
  ne (List.cons.inj (show x :: a.data = y :: b.data from congrArg String.data h)).1

theorem outsideO (b : Block) (a : String) : "C" ++ a ∉ scope b := by
  simp [scope,row,tag,priv,ext]
  exact ⟨separate a "" 'C' 'S' (by decide),fun x _ _ _ _ => separate x a 'P' 'C' (by decide),fun x _ _ => separate x a 'E' 'C' (by decide)⟩

theorem outsideC (b : SlotRelation.Block) (a : String) : "P" ++ a ∉ SlotRelation.scope b := by
  simp [SlotRelation.scope,SlotRelation.row,SlotRelation.tag,SlotRelation.part,ext]
  exact ⟨separate a "" 'P' 'S' (by decide),fun _ _ => separate _ a 'C' 'P' (by decide),fun x _ _ => separate x a 'E' 'P' (by decide)⟩

theorem witness (hi : i ∈ indices t.obs) (he : e ∈ product t.obs.external)
    (ok : t.both i) :
    joined t i e ⊆ t.seed.domain ∧ ∀ r ∈ t.rs, Models (joined t i e) r := by
  have hc : i ∈ SlotRelation.indices t.slots := by rwa [aligned_indices]
  have hm : SlotRelation.row t.slots i e ∈ (SlotRelation.relation t.slots).rows :=
    SlotRelation.member.mpr ⟨i,hc,ok.2,e,he,rfl⟩
  have om : row t.obs i e ∈ (relation t.obs).rows := member.mpr ⟨i,hi,ok.1,e,he,rfl⟩
  have inc : SlotRelation.row t.slots i e ⊆ joined t i e := by
    intro x hx
    simp only [SlotRelation.row,List.mem_append,List.mem_cons] at hx
    simp only [joined,row,List.mem_append,List.mem_cons,privateC]
    rcases hx with (h|h)|h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact List.mem_append_left _ ((ObservationLayer.witness hi he ok.1).1 h)
    · exact List.mem_append_right _ ((SlotRelation.witness hc he ok.2).1
        (List.mem_append_left _ (List.mem_cons_of_mem _ h)))
  · intro r hr x hx hv
    simp only [Tables.rs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · rcases List.mem_append.mp hx with h|h
      · exact ⟨_,om,h,fun _ m => List.mem_append_left _ m⟩
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact (outsideO t.obs _ hv).elim
    · refine ⟨_,hm,?_,inc⟩
      simp only [joined,row,List.mem_append,List.mem_cons,privateC] at hx
      simp only [SlotRelation.row,List.mem_append,List.mem_cons]
      rcases hx with ((h|h)|h)|h
      · exact Or.inl (Or.inl h)
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact (outsideC t.slots _ hv).elim
      · exact Or.inr h
      · exact Or.inl (Or.inr h)


theorem projection (hi : i ∈ indices t.obs) (he : e ∈ product t.obs.external) :
    tag t.obs i ∈ t.out ↔ t.both i := by
  constructor
  · intro h
    have stable := propagate_stable t.rs (by
      simp [Tables.rs,layer_scoped,SlotRelation.layer_scoped]) t.seed
    obtain ⟨v,hv,hx,_⟩ := stable (relation t.obs) (by simp [Tables.rs])
      (tag t.obs i) h (by simp [relation,scope,row,tag])
    obtain ⟨k,_,a,f,_,rfl⟩ := member.mp
      (show v ∈ rows t.obs (accepted t.obs) from hv)
    obtain ⟨w,hw,hy,_⟩ := stable (SlotRelation.relation t.slots) (by simp [Tables.rs])
      (SlotRelation.tag t.slots i) h (by simp [SlotRelation.relation,SlotRelation.scope,
        SlotRelation.row,SlotRelation.tag])
    obtain ⟨l,_,b,g,_,rfl⟩ := SlotRelation.member.mp
      (show w ∈ SlotRelation.rows t.slots (SlotRelation.accepted t.slots) from hw)
    exact ⟨(unique_tag hx).symm ▸ a,(SlotRelation.unique_tag hy).symm ▸ b⟩
  · intro ok
    obtain ⟨sub,m⟩ := witness hi he ok
    exact ((propagate_iff m t.seed).mpr sub) (by simp [joined,row])

theorem stable_row (hi : i ∈ indices t.obs) (he : e ∈ product t.obs.external) :
    joined t i e ⊆ t.out ↔ t.both i := by
  constructor
  · exact fun h => (projection hi he).mp (h (by simp [joined,row]))
  · intro ok
    obtain ⟨sub,m⟩ := witness hi he ok
    exact (propagate_iff m t.seed).mpr sub

def build (t : Tables) (n : Nat) :=
  BuildScan.finish (BuildScan.advance n (BuildScan.start t.obs.layer t.seed t.plans))

theorem restored (t : Tables) (n : Nat) : build t n = (t.seed,t.rs) := by
  simp [build,BuildScan.resume,BuildScan.generate,Tables.plans,Tables.rs,built,SlotRelation.built]

def restart (t : Tables) (n x y : Nat) :=
  let (d,rs) := build t n
  resume rs (pump rs d rs x) y

theorem complete (t : Tables) (n x y : Nat) (h : x+y = budget t.rs t.seed) :
    restart t n x y = ⟨propagate t.rs t.seed,[]⟩ := by
  rw [restart,restored]
  exact propagate_complete _ _ x y h

theorem paused (hi : i ∈ indices t.obs) (he : e ∈ product t.obs.external)
    (ok : t.both i) (n x y : Nat) :
    joined t i e ⊆ (restart t n x y).branch.domain := by
  rw [restart,restored]
  dsimp only
  rw [pump_add]
  obtain ⟨sub,m⟩ := witness hi he ok
  exact pump_safe m sub (List.Subset.refl _) _

theorem scan (hi : i ∈ indices t.obs) (he : e ∈ product t.obs.external)
    (ok : t.both i) {r : Relation} (hr : r ∈ t.rs) (d : Branch)
    (sub : joined t i e ⊆ d.domain) (tail : List Relation) (n : Nat) :
    let s := (RowScan.start d r tail).advance n
    joined t i e ⊆ s.old.domain ∧ joined t i e ⊆ s.finish.domain := by
  dsimp only
  rw [(RowScan.frozen _ n).1,RowScan.finish_resume,RowScan.finish_eq]
  refine ⟨sub,?_⟩
  dsimp only
  split
  · exact sub
  · exact preserve sub ((witness hi he ok).2 r hr)


/-- 未读或守卫不明时由调用方置 false，观察层清除缓存。 -/
def guarded (p : Path) : SlotRelation.Choice :=
  if p.evidence.isSome then SlotRelation.checked p.raw allowAll else .unknown

def prepare (mode : String) (l d : Nat) (q : Query) (ps : List (Path × Bool))
    (xs : List (String × List String)) : Option Tables :=
  match ObservationLayer.prepare l d q ps xs with
  | none => none
  | some b =>
    let t : Tables := ⟨b,guarded⟩
    if ["A","P","F","U"].contains mode &&
        (ps.all fun (p,_) => p.source == mode && (mode == "A" || p.base == 0)) &&
        decide (SlotRelation.scope t.slots).Nodup then some t else none

variable {mode : String} {l d : Nat} {q : Query} {ps : List (Path × Bool)}
  {xs : List (String × List String)} {p : Path} {known : Bool}

theorem prepared (h : prepare mode l d q ps xs = some t) :
    ObservationLayer.prepare l d q ps xs = some t.obs ∧ t.choose = guarded ∧
    (SlotRelation.scope t.slots).Nodup ∧
    ∀ z ∈ ps, z.1.source = mode ∧ (mode = "A" ∨ z.1.base = 0) := by
  unfold prepare at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · rename_i good
      cases h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp good
      refine ⟨by assumption,rfl,of_decide_eq_true b,?_⟩
      rintro ⟨z,k⟩ hz
      simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2 (z,k) hz
    · contradiction

def readPath (p : Path) (k : Bool) := if k then p.checked else {p with evidence := none}

theorem position (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,known)) :
    t.obs.paths[i]? = some (readPath p known) ∧
    t.slots.paths[i]? = some (slotPath guarded (readPath p known)) ∧
    t.obs.query = q ∧ t.obs.layer = l ∧ t.obs.depth = d ∧ t.obs.external = xs ∧
    p.source = mode ∧ (mode = "A" ∨ p.base = 0) ∧
    p.base ≤ p.labels.length ∧ p.labels.length ≤ p.base + d := by
  obtain ⟨r,f,_,m⟩ := prepared h
  have md := m _ (List.mem_of_getElem? atPos)
  unfold ObservationLayer.prepare at r
  dsimp only at r
  split at r
  · rename_i good
    have eq := (Option.some.inj r).symm
    have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp good).1).1 _ (List.mem_map_of_mem (List.mem_of_getElem? atPos))
    cases known <;> simp [Tables.slots,eq,List.getElem?_map,atPos,readPath,f,Path.checked] at a ⊢ <;>
      exact ⟨md.1,md.2,a⟩
  · contradiction

theorem kept (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,known)) :
    SlotRelation.accepted t.slots i = true := by
  rw [SlotRelation.accepted,SlotRelation.atPath,(position h atPos).2.1]
  change (slotPath guarded (readPath p known)).effective.test = true
  simp only [SlotRelation.Path.effective,slotPath,guarded,ite_self,ite_cond_eq_true]
  split
  · rfl
  · split
    · exact SlotRelation.checked_safe _ _
    · rfl

theorem index (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,known)) :
    i ∈ indices t.obs :=
  List.mem_range.mpr (List.getElem?_eq_some_iff.mp (position h atPos).1).choose

theorem unknown (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,known))
    (u : (readPath p known).evidence = none) (he : e ∈ product t.obs.external) :
    SlotRelation.atPath t.slots i = .unknown ∧ joined t i e ⊆ t.out := by
  constructor
  · rw [SlotRelation.atPath,(position h atPos).2.1]
    change (slotPath guarded (readPath p known)).effective = _
    simp [SlotRelation.Path.effective,slotPath,guarded,u]
  · rw [stable_row (index h atPos) he]
    exact ⟨by simp [accepted,dataAt,(position h atPos).1,u],kept h atPos⟩

theorem universal (h : prepare "U" l d q ps xs = some t) (atPos : ps[i]? = some (p,known))
    (he : e ∈ product t.obs.external) :
    SlotRelation.atPath t.slots i = .unknown ∧
    (tag t.obs i ∈ t.out ↔ accepted t.obs i = true) := by
  have src := (position h atPos).2.2.2.2.2.2.1
  constructor
  · rw [SlotRelation.atPath,(position h atPos).2.1]
    change (slotPath guarded (readPath p known)).effective = _
    cases known <;> simp [readPath,slotPath,Path.checked,src,SlotRelation.Path.effective]
  · rw [projection (index h atPos) he,Tables.both,kept h atPos,eq_self,and_true]

theorem fixed (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,true))
    (g : SlotRelation.Input) (ys : List Slot)
    (c : SlotRelation.atPath t.slots i = .fixed g (some ys)) :
    SlotRelation.fromRaw p.raw allowAll = .ok (g,ys) ∧ SlotRelation.Bridge g ys ∧
      Matching.Valid g.graph g.stock ys := by
  rw [SlotRelation.atPath,(position h atPos).2.1] at c
  change (slotPath guarded p.checked).effective = _ at c
  simp only [SlotRelation.Path.effective,slotPath,guarded,Path.checked] at c
  split at c
  · contradiction
  split at c
  · unfold SlotRelation.checked at c
    split at c
    · contradiction
    split at c
    · rename_i good
      cases c
      exact ⟨by assumption,good,(g.exact_iff ys).mp ((SlotRelation.bag_iff _ _ good.1).mpr good.2)⟩
    · contradiction
  · contradiction

variable {j : Lean.Json} {s u : State}

theorem exact_item (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,true))
    (he : e ∈ product t.obs.external) (parse : Lean.Json.parse p.raw = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok s)
    (run : replay Round.program s p.labels = .ok u) :
    t.both i ↔ q.agrees j s = true ∧ exactView q.target u = true := by
  have hp : t.obs.paths[i]? = some p.checked := (position h atPos).1
  rw [Tables.both,kept h atPos,eq_self,and_true,← ObservationLayer.stable_row (index h atPos) he,
      ObservationLayer.exact_item hp he parse init run,(position h atPos).2.2.1]

theorem true_pause (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,true))
    (he : e ∈ product t.obs.external) (parse : Lean.Json.parse p.raw = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok s)
    (run : replay Round.program s p.labels = .ok u)
    (first : q.agrees j s = true) (hit : exactView q.target u = true) (n x y : Nat) :
    joined t i e ⊆ (restart t n x y).branch.domain :=
  paused (index h atPos) he ((exact_item h atPos he parse init run).mpr ⟨first,hit⟩) n x y

theorem split_run {ls : List Label} (run : replay Round.program s ls = .ok u) (k : Nat) :
    ∃ v, replay Round.program s (ls.take k) = .ok v ∧
      replay Round.program v (ls.drop k) = .ok u := by
  induction ls generalizing s k with
  | nil => exact ⟨s,by simp [replay],by simpa using run⟩
  | cons a ls ih =>
    cases k with
    | zero => exact ⟨s,rfl,run⟩
    | succ k =>
      rw [replay] at run
      obtain ⟨v,edge,tail⟩ := SlotBridge.bindOK.mp run
      obtain ⟨w,b,c⟩ := ih tail k
      exact ⟨w,by simp [replay,edge,Except.bind,b],c⟩

theorem reverse (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,true))
    (he : e ∈ product t.obs.external) (parse : Lean.Json.parse p.raw = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok s)
    (run : replay Round.program s p.labels = .ok u) (live : tag t.obs i ∈ t.out) :
    q.agrees j s = true ∧ exactView q.target u = true ∧
    (p.labels.drop p.base).length ≤ d ∧
    ∃ v, replay Round.program s (p.labels.take p.base) = .ok v ∧
      replay Round.program v (p.labels.drop p.base) = .ok u ∧ fits q.target v = true := by
  obtain ⟨a,b⟩ := (exact_item h atPos he parse init run).mp ((projection (index h atPos) he).mp live)
  obtain ⟨v,c,f⟩ := split_run run p.base
  have bound := (position h atPos).2.2.2.2.2.2.2.2.2
  exact ⟨a,b,by rw [List.length_drop]; omega,v,c,f,fits_of_replay f b⟩

theorem total (h : prepare mode l d q ps xs = some t) (he : e ∈ product t.obs.external)
    (k : Nat) : ((joined t k e).map Prod.fst).Nodup := by
  have a := total_row (prepared h).1 he k
  have b := (prepared h).2.2.1
  rw [← SlotRelation.keys t.slots k he] at b
  simp only [SlotRelation.row,List.map_append,List.map_cons,List.Nodup,List.pairwise_append,List.pairwise_cons] at b
  rw [joined,List.map_append,List.Nodup,List.pairwise_append]
  refine ⟨a,b.1.2,?_⟩
  intro x hx y hy eq
  subst y
  rw [keys t.obs k he] at hx
  obtain ⟨_,hmem,rfl⟩ := List.mem_map.mp hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hmem
  exact outsideO _ _ hx

/-- 在同一条成功史上按任意切点取下一边，授权前缀仍由正式判据决定。 -/
theorem edge (h : prepare mode l d q ps xs = some t) (atPos : ps[i]? = some (p,true))
    (he : e ∈ product t.obs.external) (parse : Lean.Json.parse p.raw = .ok j)
    (init : Flow.beginGame Round.program Round.extra j = .ok s)
    (run : replay Round.program s p.labels = .ok u) (live : tag t.obs i ∈ t.out)
    (k : Nat) {a : Label} {ls : List Label} (cut : p.labels.drop k = a :: ls) :
    ∃ v w, replay Round.program s (p.labels.take k) = .ok v ∧
      step Round.program v a = .ok w ∧ replay Round.program w ls = .ok u ∧
      fits q.target v = true ∧ fits q.target w = true := by
  obtain ⟨v,pre,tail⟩ := split_run run k
  have hit := (reverse h atPos he parse init run live).2.1
  have first := fits_of_replay tail hit
  rw [cut,replay] at tail
  obtain ⟨w,step,rest⟩ := SlotBridge.bindOK.mp tail
  exact ⟨v,w,pre,step,rest,first,fits_of_replay rest hit⟩

theorem checked_fixed (raw : String) (g : SlotRelation.Input) (ys : List Slot)
    (read : SlotRelation.fromRaw raw allowAll = .ok (g,ys)) (ok : SlotRelation.Bridge g ys) :
    SlotRelation.checked raw allowAll = .fixed g (some ys) := by
  unfold SlotRelation.Bridge at ok
  simp only [SlotRelation.checked,read,if_pos ok]

end Joint.JointRelation
