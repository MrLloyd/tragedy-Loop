import Protagonist.ModulePlacedNative

/-! 补入、局外人、主副线槽和普通平民都服从同一模组来源约束。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Deal
  Rule.Deal.Evidence Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 3100000

variable {z : Seed} {g : Input} {d : Digits} {p : Structure} {m : String}

theorem Cast.added (h : Cast z g d) {a : String} (yes : g.p.added = some a) :
    a ∈ ["杀手","主谋","因果残片"] := by
  have checked := checked_test (k := "F2.附参") (f := "附参") (x := paramsOK) h.legal
    (List.mem_iff_getElem?.mpr ⟨8,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩
  unfold paramsOK at checked
  have ok := checked_each checked _ (List.mem_iff_getElem?.mpr ⟨6,rfl⟩)
  let snap := validView (CastWire.expected z g d)
  have lookup : snap.now.lookup "extra.added" = some (CastWire.vKey "身份" g.p.added) :=
    (visible_lookup (show grant Casting.schema 0 .now "extra.added" = some (.opt roleT)
      by decide +kernel) _).trans rfl
  rw [yes] at lookup
  have read : eval (after Progress.checks "F2.附参") snap [("_单位",.b true)] (ex "added") =
      .ok (.just (.key "身份" a)) := field_now lookup
  have has : eval (after Progress.checks "F2.附参") snap [("_单位",.b true)]
      (present (ex "added")) = .ok (.b true) := by
    rw [present,eval.eq_4,read];rfl
  change eval _ snap _ (hasValue "added" _) = _ at ok
  rw [hasValue,imp,Death.eval_cond has,if_pos rfl] at ok
  have one := (checked_both ok).1
  simp [E.has,Casting.get,klist,role,E.key,eval.eq_5,eval.eq_1,read,Binary.apply,
    Bind.bind,Except.bind,Pure.pure,Except.pure] at one
  simpa using one

def Native (m : String) (r : Slot) :=
  r.front ∈ nativeRoles m ∧ ∀ k, r.back = some k → k ∈ nativeRoles m ∧ m = "AHR"

theorem native_decoded {face b r}
    (ok : nativePair m face = true) (run : Make.slot (.pair face b) = .ok r) : Native m r := by
  unfold nativePair at ok
  split at ok <;> try contradiction
  · cases b <;> try contradiction
    rename_i kind ty rows
    cases kind <;> try contradiction
    rw [Make.slot] at run
    obtain ⟨_,_,step⟩ := ok_bind run
    cases step
    obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨List.contains_iff_mem.mp front,fun _ h => by cases h; simpa using back⟩
  · cases b <;> try contradiction
    rename_i kind ty rows
    cases kind <;> try contradiction
    rw [Make.slot] at run
    obtain ⟨_,_,step⟩ := ok_bind run
    cases step
    exact ⟨List.contains_iff_mem.mp ok,fun _ h => by cases h⟩

theorem slot_origin {xs ys r} (mapped : List.mapM Make.slot xs = .ok ys) (mem : r ∈ ys) :
    ∃ x ∈ xs, Make.slot x = .ok r := by
  induction xs generalizing ys with
  | nil => cases mapped;contradiction
  | cons v xs ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨y,one,rest⟩ := ok_bind mapped
    obtain ⟨tail,many,all⟩ := ok_bind rest
    cases all
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.mem_cons_self ..,one⟩
    obtain ⟨x,m,chosen⟩ := ih many later
    exact ⟨x,List.mem_cons_of_mem _ m,chosen⟩

theorem load_data {q : Structure} (load : Make.loadSlots m p = .ok q) :
    q.added = p.added ∧ q.outsiders ⊆ Make.identities m ∧
    ∃ xs, eval (SlotValid.deps.drop 4) (SlotValid.view (Make.fieldRow m p)) SlotValid.unitRow slotExpr =
      .ok (.many .seq slotT xs) ∧ List.mapM Make.slot xs = .ok q.slots := by
  have root : locate "F2.槽" Casting.library = some (pureDef "F2.槽" (seqT slotT) slotExpr,SlotValid.deps.drop 4) := rfl
  unfold Make.loadSlots at load
  obtain ⟨_,h,r⟩ := ok_bind load
  split at r <;> try contradiction
  obtain ⟨_,_,rest⟩ := ok_bind r
  split at rest <;> try contradiction
  obtain ⟨_,mapped,last⟩ := ok_bind rest
  cases last
  obtain ⟨_,_,_,read,_,typed⟩ := (SlotValid.root root).mp h
  cases typed
  exact ⟨rfl,fun _ h => (List.mem_filter.mp h).1,_,read,mapped⟩

theorem extra_native {x out} {lib : Library} {snap : Snapshot} {env : Row}
    (read : eval lib snap env (ex "added") = .ok (CastWire.vKey "身份" p.added))
    (ok : ∀ a, p.added = some a → a ∈ ["杀手","主谋","因果残片"])
    (run : eval lib snap env FSTable.extra = .ok out) (mem : Has x out) :
    ∃ face src, x = .pair face src ∧ nativePair m face = true := by
  obtain ⟨_,_,ys,rfl,inside⟩ := mem
  unfold FSTable.extra at run
  dsimp only [slotExpr,E.cat] at run
  rw [eval.eq_6,present,eval.eq_4,read] at run
  cases eq : p.added with
  | none =>
    rw [eq] at run
    change eval _ _ _ (.empty .seq slotT) = _ at run
    rw [E.empty,eval.eq_1] at run;cases run;contradiction
  | some k =>
    have name := ok k eq
    rw [eq] at run read
    change eval _ _ _ (.one .seq _) = _ at run
    rw [E.one,eval.eq_4,E.pair,eval.eq_5,single,E.pair,eval.eq_5,Casting.get,eval.eq_5,read,
      role,E.key,eval.eq_1,eval.eq_1,E.one,eval.eq_4,E.pair,eval.eq_5,rule,E.key,eval.eq_1,E.n,eval.eq_1] at run
    let obj := V.pair (.pair (.key "身份" k) (.null roleT))
      (.many .bag sourceT [.pair (.key "规则" "LL.R9") (.n 1)])
    have equal : [obj] = ys := congrArg FSTable.values (Except.ok.inj run)
    rw [←equal,List.mem_singleton] at inside
    subst x
    exact ⟨_,_,rfl,List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ name))⟩

theorem load_native (h : Cast z g d) (load : Make.loadSlots z.m p = .ok g.p) :
    ∀ r ∈ g.p.slots, Native z.m r := by
  obtain ⟨plus,_,xs,read,mapped⟩ := load_data load
  intro r mem
  obtain ⟨x,seen,run⟩ := slot_origin mapped mem
  rw [FSTable.split_slot] at read
  rcases Agree.from_cat read (x := x) ⟨_,_,_,rfl,seen⟩ with ⟨_,extra,hit⟩|⟨_,rows,hit⟩
  · have look : (SlotValid.view (Make.fieldRow z.m p)).now.lookup "extra.added" =
        some (CastWire.vKey "身份" p.added) :=
      (visible_lookup (show grant Casting.schema 0 .now "extra.added" = some (.opt roleT)
        by decide +kernel) _).trans rfl
    obtain ⟨face,src,rfl,native⟩ := extra_native (m := z.m) (p := p) (field_now look)
      (fun _ yes => h.added (plus.trans yes)) extra hit
    exact native_decoded native run
  · obtain ⟨list,face,prior,vs,source,in_rows,part,in_part⟩ := Ledger.Power.flat_member rows hit
    obtain ⟨b,rfl⟩ := portion part in_part
    have look : (SlotValid.view (Make.fieldRow z.m p)).now.lookup "m" = some (.key "模组" z.m) :=
      (visible_lookup (show grant Casting.schema 0 .now "m" = some scopeT by decide +kernel) _).trans rfl
    exact native_decoded (project_face look source in_rows) run

theorem Cast.native (h : Cast z g d) (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (a : String) : Native z.m (slot g d a) := by
  obtain ⟨p,load⟩ := loaded
  obtain ⟨_,_,dec⟩ := h.pos
  unfold slot base
  cases given : (whole g d).lookup (originalName d (host a)) with
  | none => exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩
  | some r =>
    change Native z.m r
    have pool := pooled dec (a := originalName d (host a)) (r := r) (by
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp given
      rw [eq];simp)
    unfold ModuleSupport.pool at pool
    split at pool
    · obtain ⟨k,m,rfl⟩ := List.mem_map.mp pool
      exact ⟨List.mem_append_right _ ((load_data load).2.1 m),fun _ e => by contradiction⟩
    rcases List.mem_append.mp pool with ordinary|common
    · exact load_native h load _ ordinary
    obtain rfl := List.mem_singleton.mp common
    exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩

end Joint.ModuleSupport.Real
