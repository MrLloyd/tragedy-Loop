import Protagonist.ModuleDisclosureBatch

namespace Joint.ModuleSupport.Disclosure
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Space.Cost Rule.Deal.Evidence Origin Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000


/-- 对任何已走完的步，末尾没有揭示的后缀不能含有“盘面、揭示”标记。 -/
def Closed (xs : List Msg) := ∀ p q, xs = p ++ q → Single q → group ∉ q

theorem Closed.append {xs ys} (left : Closed xs) (right : Closed ys) : Closed (xs ++ ys) := by
  intro p q eq quiet
  rcases List.append_eq_append_iff.mp eq with ⟨a,_,e⟩|⟨a,e,rfl⟩
  · exact right a q e quiet
  · exact fun m => (List.mem_append.mp m).elim
      (left p a e (fun z h => quiet _ (List.mem_append_left _ h)))
      (right [] ys rfl (fun z h => quiet _ (List.mem_append_right _ h)))

theorem excludes {ms} (no : NoGroup ms) (a : String) : group ∉ col a ms := by
  intro hit
  obtain ⟨_,m,e⟩ := List.mem_map.mp hit
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact no _ (List.mem_filter.mp h).1 (congrArg Prod.fst e)

theorem intact {ms part body tail} {a : String} (seat : a ∈ who)
    (form : ms = part ++ body ++ tail) (none : NoGroup (body ++ tail))
    (shape : part = [] ∨ part = [⟨who,"同时",(body.filter result).map Message.kind⟩]) :
    Closed (col a ms) := by
  have no := excludes none a
  rw [form,List.append_assoc,col_append]
  rcases shape with rfl|rfl
  · intro p q eq _ hit
    change col a (body ++ tail) = p ++ q at eq
    exact no (eq.symm ▸ List.mem_append_right p hit)
  let m : Msg := ("同时",(body.filter result).map Message.kind)
  have first : col a [⟨who,"同时",(body.filter result).map Message.kind⟩] = [m] := by
    simp only [col,project,List.filter_cons,List.contains_iff_mem.mpr seat];rfl
  rw [first,List.singleton_append]
  intro p q eq silent hit
  cases p with
  | cons x xs =>
    have e := (List.cons.inj eq).2
    exact no (e.symm ▸ List.mem_append_right xs hit)
  | nil =>
    rw [List.nil_append] at eq
    subst q
    have mark := (List.mem_cons.mp hit).resolve_right no
    have revealKind : "揭示" ∈ (body.filter result).map Message.kind := by
      change "揭示" ∈ m.2
      rw [← mark];exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨x,h,k⟩ := List.mem_map.mp revealKind
    obtain ⟨mem,yes⟩ := List.mem_filter.mp h
    have audience := beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1
    apply silent (canon (x.kind,x.args)) _ k
    apply List.mem_cons_of_mem
    rw [col_append]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr (audience.symm ▸ seat)⟩,rfl⟩,rfl⟩)

variable {j : Lean.Json} {root s u : State} {a : String}
theorem closed (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (seat : a ∈ who) : Closed (visible s a) := by
  induction reach with
  | initial =>
    simp [visible,(Finale.initial_control init).1,Closed]
  | @extend s u l prev ran ih =>
    obtain ⟨n,norm,lab,run⟩ := edge_iff.mp ran
    obtain ⟨ms,sent,_⟩ := EffectSupport.delta run
    obtain ⟨_,_,_,old,_,_,h⟩ := from_step init prev norm lab sent
    obtain ⟨d,ds,_,_,rd,dec,_⟩ := h.placement init prev a
    have prior : NoGroup old := by
      intro m mem eq
      have check := Tagged.point init prev h mem
      rw [eq] at check;contradiction
    have diffOnly : NoGroup ds := by
      rw [Rule.Source.actual_view h.node] at rd
      obtain ⟨_,_,_,_,_,_,rfl⟩ := difference (current h init prev) rd dec
      unfold delivered NoGroup
      split <;> simp
    obtain ⟨_,_,_,e,x,y⟩ := batch h.decoded h.publish h.published rd dec prior diffOnly
    rw [h.recorded run,visible_record]
    exact ih.append (intact seat e x y)

theorem mapped (p i ms) : (records p i ms).map Read.msg = ms := by
  induction ms generalizing p i with
  | nil => rfl
  | cons m ms ih => rw [records,List.map_cons,ih]

def Older (us : List Read) := ∀ x y zs, us = x::y::zs → selfGift y x "临时工？" ≠ true

theorem Closed.end_safe {xs} (inv : Closed xs) {drop ys}
    (end_ : (records {} 0 xs).reverse = drop ++ ys)
    (skip : ∀ u ∈ drop, Read.kind u = "跟随") : Older ys := by
  intro x y zs eq gift
  simp only [selfGift,Bool.and_eq_true,beq_iff_eq] at gift
  rw [eq] at end_
  have m := congrArg (List.map Read.msg) end_
  rw [List.map_reverse,mapped] at m
  have col := congrArg List.reverse m
  rw [List.reverse_reverse,List.map_append,List.map_cons,List.map_cons,List.reverse_append,
    List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc] at col
  refine inv _ _ col ?_ (by simp [gift.1.1,group])
  intro k hit
  simp only [List.mem_append,List.mem_singleton,List.mem_reverse,List.mem_map] at hit
  rcases hit with rfl|rfl|⟨u,h,rfl⟩
  · rw [gift.1.1];decide
  · change x.kind ≠ _;rw [gift.1.2];decide
  · change u.kind ≠ _;rw [skip u h];decide

def Recent (us : List Read) := ∀ r ∈ us, ∀ b, selfGift b r "临时工？" ≠ true

theorem safe_append {xs ys} (inv : Closed xs) (safe : Recent ys)
    {us drop} (end_ : ys ++ (records {} 0 xs).reverse = drop ++ us)
    (skip : ∀ u ∈ drop, Read.kind u = "跟随") : Older us := by
  rcases List.append_eq_append_iff.mp end_ with ⟨more,rfl,e⟩|⟨more,e,rfl⟩
  · exact inv.end_safe e (fun u m => skip u (List.mem_append_right _ m))
  cases more with
  | nil => exact inv.end_safe (drop:=[]) rfl (by simp)
  | cons a more =>
    intro x y zs eq
    cases List.cons.inj eq |>.1
    exact safe a (by simp [e]) y

end Joint.ModuleSupport.Disclosure
