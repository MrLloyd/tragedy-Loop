import Protagonist.SlotValid

namespace Joint.SlotRows
open Rule Rule.Casting SlotValid SlotBridge SlotRelation

set_option maxHeartbeats 2000000

/-- 首层引用必须连同余库一起相等，子调用才可共用求值。 -/
theorem same {l m : Library} (s : Snapshot) (e : E)
    (h : ∀ k ∈ e.links, locate k l = locate k m) (ρ : Row) :
    eval l s ρ e = eval m s ρ e := by
  induction e generalizing ρ <;> simp only [E.links,List.mem_append,List.mem_cons,
    forall_eq_or_imp,or_imp,forall_and] at h
  case call k x ih =>
    rw [eval,eval,ih h.2,h.1 k rfl]
  all_goals
    rw [eval,eval]
  all_goals first
    | rfl
    | rename_i i j k; simp only [i h.1.1,j h.1.2,k h.2]
    | rename_i i j; simp only [i h.1,j h.2]
    | rename_i i; simp only [i h]

def leftDef := pureDef "左列" (seqT slotT) allocationRows
def stockDef := pureDef "F2.槽" (seqT slotT) slotExpr
def tailLib := assignment.drop 4 ++ catalog

theorem left (s : Snapshot) (ρ : Row) :
    eval library s ρ allocationRows = eval (castDef :: deps) s ρ allocationRows := by
  apply same
  have links : allocationRows.links = ["F2.槽"] := rfl
  simp only [links,List.mem_singleton]
  rintro _ rfl
  rfl

theorem extraCheck {r} (h : Valid r) : check schema 0 (leftDef :: library) = .ok () := by
  rw [check,(checks h).1]
  rfl

theorem right (r : Row) (x : V) :
    Formal.read r "F2.槽" = .ok x ↔
    check schema 0 library = .ok () ∧ eval deps (view r) unitRow slots = .ok x ∧
    x.valid = true ∧ x.ty = seqT slotT := by
  have a : locate "F2.槽" library = some (stockDef,tailLib) := rfl
  have b : locate "F2.槽" deps = some (stockDef,tailLib) := rfl
  unfold Formal.read
  rw [root a]
  change _ ↔ _ ∧ eval _ _ _ (expr "F2.槽") = _ ∧ _
  rw [call b]
  simp only [show (V.b true).valid = true from rfl, show (V.b true).ty = stockDef.input from rfl,
    true_and]
  rfl

theorem appendStep {l s ρ e t xs y}
    (h : eval l s (("分配卡",y)::("累计.分配卡",.many .seq t xs)::ρ)
      ((acc "分配卡").cat e) = .ok z) :
    ∃ ys, z = .many .seq t (xs ++ ys) := by
  unfold E.cat at h
  rw [eval] at h
  have a : eval l s (("分配卡",y)::("累计.分配卡",.many .seq t xs)::ρ)
      (acc "分配卡") = .ok (.many .seq t xs) := by rw [acc,v,eval]; rfl
  rw [a] at h
  simp only [bindOK,Except.ok.injEq,Pure.pure,Except.pure] at h
  obtain ⟨_,rfl,u,_,hu⟩ := h
  cases u <;> try contradiction
  rename_i _ _ ys _
  cases hu
  exact ⟨ys,rfl⟩

theorem sequence {l s ρ e t xs z} (vs : List V)
    (h : vs.foldlM (fun a y => eval l s (("分配卡",y)::("累计.分配卡",a)::ρ)
      ((acc "分配卡").cat e)) (.many .seq t xs) = .ok z) :
    ∃ ys, z = .many .seq t ys := by
  induction vs generalizing xs with
  | nil => cases h; exact ⟨_,rfl⟩
  | cons y vs ih =>
    rw [List.foldlM_cons,bindOK] at h
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨_,rfl⟩ := appendStep ha
    exact ih h

theorem shape {l s ρ z} (h : eval l s ρ allocationRows = .ok z) :
    ∃ ys, z = .many .seq slotT ys := by
  obtain ⟨_,_,hb⟩ := binding h
  unfold flat at hb
  rw [eval,bindOK] at hb
  obtain ⟨u,_,hu⟩ := hb
  cases u <;> try contradiction
  rename_i k t vs hroster
  cases k <;> try contradiction
  simp only [E.empty,eval.eq_1,bindOK,Except.ok.injEq,Pure.pure,Except.pure] at hu
  obtain ⟨_,rfl,hu⟩ := hu
  exact sequence (xs := []) vs hu

theorem transfer {t : Ty} {us vs : List V}
    (eq : Binary.apply .eq (.pack .bag t us) (.pack .bag t vs) = .ok (.b true))
    (hv : (V.many .seq t vs).valid = true) :
    us.Perm vs ∧ (V.many .seq t us).valid = true := by
  have h : V.pack .bag t us = V.pack .bag t vs := by simpa [Binary.apply] using eq
  have k := (V.many.inj h).2.2
  simp only [arrange] at k
  have p : us.Perm vs := (List.mergeSort_perm us _).symm.trans
    ((List.Perm.of_eq k).trans (List.mergeSort_perm vs _))
  refine ⟨p,?_⟩
  simp [V.valid,List.all_eq_true] at hv ⊢
  exact fun x hx => hv x (p.mem_iff.mp hx)


/-- 不假定加载。左式的种类与类型来自真实的追加操作。 -/
theorem raw {r} (h : Valid r) :
    ∃ j us vs,
      eval library (view r) unitRow allocationRows = .ok (.many .seq slotT us) ∧
      eval deps (view r) unitRow slots = .ok (.many j slotT vs) ∧
      Binary.apply .eq (.pack .bag slotT us) (.pack .bag slotT vs) = .ok (.b true) := by
  obtain ⟨i,j,t,us,vs,a,b,c⟩ := allocation h
  obtain ⟨_,he⟩ := shape a
  cases he
  exact ⟨_,_,_,(left _ _).trans a,b,c⟩

theorem columns {r g xs} (h : Valid r) (load : Formal.load r allowAll = .ok (g,xs)) :
    ∃ us vs,
      eval (castDef :: deps) (view r) unitRow allocationRows = .ok (.many .seq slotT us) ∧
      eval deps (view r) unitRow slots = .ok (.many .seq slotT vs) ∧
      readRows r = .ok (.many .seq slotT us) ∧
      Formal.read r "F2.槽" = .ok (.many .seq slotT vs) ∧
      us.Perm vs ∧
      Binary.apply .eq (.pack .bag slotT us) (.pack .bag slotT vs) = .ok (.b true) := by
  obtain ⟨j,us,vs,a,b,c⟩ := raw h
  obtain ⟨_,_,_,_,_,_,_,hr,_⟩ := load_data load
  obtain ⟨_,he,hv,_⟩ := (right _ _).mp hr
  rw [b] at he
  cases he
  obtain ⟨p,ok⟩ := transfer c hv
  refine ⟨_,_,(left _ _).symm.trans a,b,?_,hr,p,c⟩
  have loc : locate "左列" (leftDef :: library) = some (leftDef,library) := rfl
  exact (root loc).mpr ⟨extraCheck h,rfl,rfl,a,ok,rfl⟩



/-- 折叠体可读取的自由变量。绑定只在其作用域内遮蔽。 -/
def free : E → List String
  | .var n => [n]
  | .lit _ | .field .. => []
  | .un _ x | .call _ x => free x
  | .bin _ x y => free x ++ free y
  | .cond x y z => free x ++ free y ++ free z
  | .bind n x y => free x ++ (free y).filter (· != n)
  | .fold i a x y z => free x ++ free y ++ (free z).filter (fun k => k != i && k != a)

theorem scope (l : Library) (s : Snapshot) (e : E) {ρ τ : Row}
    (h : ∀ k ∈ free e, ρ.lookup k = τ.lookup k) :
    eval l s ρ e = eval l s τ e := by
  induction e generalizing ρ τ <;> simp only [free,List.mem_append,List.mem_filter,
    Bool.and_eq_true,bne_iff_ne,or_imp,forall_and,List.mem_singleton] at h
  case var n => rw [eval,eval,h n rfl]
  case bind n x y i j =>
    rw [eval,eval,i h.1]
    congr 1
    funext u
    apply j
    intro k hk
    by_cases a : k = n
    · simp [a]
    · simp [List.lookup_cons,a,h.2 k ⟨hk,a⟩]
  case fold n a x y z i j k =>
    have b : ∀ u w, eval l s ((n,u)::(a,w)::ρ) z = eval l s ((n,u)::(a,w)::τ) z := by
      intro u w
      apply k
      intro q hq
      by_cases hn : q = n
      · simp [hn]
      by_cases ha : q = a
      · subst q; simp [List.lookup_cons,hn]
      simp [List.lookup_cons,hn,ha,h.2 q ⟨hq,hn,ha⟩]
    rw [eval,eval,i h.1.1,j h.1.2]
    simp only [b]
  all_goals rw [eval,eval]
  all_goals first
    | rename_i i j k; simp only [i h.1.1,j h.1.2,k h.2]
    | rename_i i j; simp only [i h.1,j h.2]
    | rename_i i; simp only [i h]

def cardVar := v "分配卡"
def face := faceOf cardVar
def testFace := neg face common
def leftItem := E.cond (both (ordinary cardVar) testFace)
  (.one .seq (face.pair (source cardVar))) (.empty .seq slotT)
def fullItem := E.cond (ordinary cardVar) (.one .seq (cardVar.first.pair
  (face.pair (.cond testFace (source cardVar) (.empty .bag sourceT)))))
  (.empty .seq (.pair cardT slotT))
def env (x a z : V) : Row := [("分配卡",x),("累计.分配卡",a),("槽表",z)] ++ unitRow

theorem independent (s : Snapshot) (x a b z : V) :
    eval library s (env x a z) leftItem = eval library s (env x b z) leftItem := by
  apply scope
  have bound : (free leftItem).all (fun k => k == "分配卡" || k == "槽表") = true := rfl
  intro k hk
  have t := List.all_eq_true.mp bound k hk
  simp at t
  rcases t with rfl|rfl <;> rfl


def plain := V.pair (.key "身份" "平民") (.null roleT)
def blank := V.pair plain (.many .bag sourceT [])
def project : V → List V
  | .pair _ u => if u = blank then [] else [u]
  | _ => []

theorem item {s ρ t ws}
    (h : eval library s ρ fullItem = .ok (.many .seq t ws)) :
    ∃ u, eval library s ρ leftItem = .ok (.many .seq u (ws.flatMap project)) := by
  rcases branch h with ⟨ho,hf⟩|⟨ho,hf⟩
  · unfold E.one E.pair at hf
    rw [eval,eval,bindOK] at hf
    obtain ⟨_,hp,hh⟩ := hf
    rw [bindOK] at hp
    obtain ⟨c,_,hp⟩ := hp
    rw [bindOK] at hp
    obtain ⟨_,hp,hp'⟩ := hp
    cases hp'
    rw [eval,bindOK] at hp
    obtain ⟨f,he,hp⟩ := hp
    rw [bindOK] at hp
    obtain ⟨b,hb,hp⟩ := hp
    cases hp
    cases hh
    have test : eval library s ρ testFace = .ok (.b (!(f == plain))) := by
      unfold testFace neg no E.eq
      rw [eval,eval,he]
      have hc : eval library s ρ common = .ok plain := by
        unfold common single E.pair role E.key
        rw [eval,eval,eval]; rfl
      rw [hc]; rfl
    unfold leftItem both
    rw [eval,eval,ho]
    rcases branch hb with ⟨ht,hs⟩|⟨ht,hs⟩
    · rw [ht] at test
      have ne : f ≠ plain := by simpa using test.symm
      have nn : V.pair f b ≠ blank := fun eq => ne (V.pair.inj eq).1
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,project,if_neg nn]
      refine ⟨(V.pair f b).ty,?_⟩
      simp only [Bind.bind,Except.bind,ht,↓reduceIte]
      unfold E.one E.pair
      rw [eval,eval,he,hs]; rfl
    · rw [ht] at test
      have eq : f = plain := by simpa using test.symm
      subst f
      rw [E.empty,eval] at hs
      cases hs
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,project,if_pos rfl,
        Bind.bind,Except.bind,ht,↓reduceIte]
      simp [blank,E.empty,eval,Pure.pure,Except.pure]
  · rw [E.empty,eval] at hf
    cases hf
    unfold leftItem both
    rw [eval,eval,ho]
    simp [Bind.bind,Except.bind,E.b,E.empty,eval,Pure.pure,Except.pure]

def stepAt (s : Snapshot) (z : V) (e : E) (a x : V) :=
  eval library s (env x a z) ((acc "分配卡").cat e)

theorem push (s : Snapshot) (z x : V) (e : E) (t : Ty) (xs : List V) :
    stepAt s z e (.many .seq t xs) x =
      (eval library s (env x (.many .seq t xs) z) e >>= fun v =>
        Binary.apply .append (.many .seq t xs) v) := by
  unfold stepAt E.cat
  rw [eval,acc,v,eval]; rfl

def named := Ty.pair cardT slotT

theorem together {s z out} (vs : List V) (xs : List V)
    (h : vs.foldlM (stepAt s z fullItem) (.many .seq named xs) = .ok out) :
    ∃ ys, out = .many .seq named ys ∧
      vs.foldlM (stepAt s z leftItem) (.many .seq slotT (xs.flatMap project)) =
        .ok (.many .seq slotT (ys.flatMap project)) := by
  induction vs generalizing xs with
  | nil => cases h; exact ⟨_,rfl,rfl⟩
  | cons x vs ih =>
    rw [List.foldlM_cons,bindOK] at h
    obtain ⟨a,ha,h⟩ := h
    rw [push,bindOK] at ha
    obtain ⟨u,hu,ha⟩ := ha
    have fmt : ∃ t ws, u = .many .seq t ws := by
      rcases branch hu with ⟨_,he⟩|⟨_,he⟩
      · rw [E.one,eval,bindOK] at he
        obtain ⟨_,_,he⟩ := he
        cases he
        exact ⟨_,_,rfl⟩
      · rw [E.empty,eval] at he
        cases he
        exact ⟨_,_,rfl⟩
    obtain ⟨_,ws,rfl⟩ := fmt
    obtain ⟨_,hl⟩ := item hu
    cases ha
    obtain ⟨ys,hout,hy⟩ := ih (xs ++ ws) h
    refine ⟨ys,hout,?_⟩
    rw [List.foldlM_cons,push,independent s x _ (.many .seq named xs),hl]
    rw [List.flatMap_append] at hy
    exact hy

def decodePair (x : V) : Result (String × Slot) := do
  let .pair (.key _ a) s := x | throw "姓名格式"
  return (a,← Make.slot s)

theorem ordered {r ps} (v : Formal.values r = .ok ps) :
    ∃ ys, ys.mapM decodePair = .ok ps ∧ V.validItems named ys = true ∧
      eval library (view r) unitRow allocationRows =
        .ok (.many .seq slotT (ys.flatMap project)) := by
  unfold Formal.values at v
  rw [bindOK] at v
  obtain ⟨u,hu,hp⟩ := v
  let d := pureDef "普通获配" (seqT named) Formal.resolved
  have loc : locate "普通获配" (d :: library) = some (d,library) := rfl
  obtain ⟨_,_,_,he,hv,ht⟩ := (root loc).mp hu
  change eval library (view r) unitRow Formal.resolved = .ok u at he
  obtain ⟨z,hz,hb⟩ := binding he
  unfold flat at hb
  rw [eval,bindOK] at hb
  obtain ⟨w,hw,hh⟩ := hb
  cases w <;> try contradiction
  rename_i k t vs
  cases k <;> try contradiction
  simp only [E.empty,eval.eq_1,bindOK,Pure.pure,Except.pure,Except.ok.injEq] at hh
  obtain ⟨_,rfl,hh⟩ := hh
  obtain ⟨ys,rfl,hy⟩ := together (s := view r) (z := z) vs [] hh
  refine ⟨ys,hp,?_,?_⟩
  · rw [V.valid] at hv
    exact (Bool.and_eq_true _ _ |>.mp hv).2
  · unfold allocationRows flat
    rw [eval,hz]
    simp only [Bind.bind,Except.bind]
    rw [eval,hw,E.empty,eval]
    exact hy


theorem emptySlot {x : V} (ty : x.ty = slotT) (h : Make.slot x = .ok civilian) :
    x = blank := by
  cases x <;> try contradiction
  rename_i f b
  obtain ⟨tf,tb⟩ := Ty.pair.inj ty
  cases f <;> try contradiction
  rename_i a back
  obtain ⟨ta,tr⟩ := Ty.pair.inj tf
  cases a <;> try contradiction
  rename_i sort name
  have e : sort = "身份" := Ty.key.inj ta
  subst sort
  cases b <;> try contradiction
  rename_i k t ss
  obtain ⟨rfl,rfl⟩ := Ty.many.inj tb
  rw [Make.slot,bindOK] at h
  obtain ⟨ys,hy,h⟩ := h

  cases back <;> try contradiction
  · rename_i t
    have eq : t = roleT := Ty.opt.inj tr
    subst t
    cases h
    have nil := congrArg List.length (mapped hy)
    simp at nil
    have zero := List.length_eq_zero_iff.mp nil.symm
    subst ss
    rfl
  · rename_i a
    cases a <;> cases h

theorem decoded {ys : List V} {ps} (ty : V.validItems named ys = true)
    (h : ys.mapM decodePair = .ok ps) :
    (ys.flatMap project).mapM Make.slot = .ok (filled (ps.map Prod.snd)) := by
  induction ys generalizing ps with
  | nil => cases h; rfl
  | cons x ys ih =>
    simp only [V.validItems,Bool.and_eq_true,beq_iff_eq] at ty
    rw [List.mapM_cons,bindOK] at h
    obtain ⟨p,hp,h⟩ := h
    rw [bindOK] at h
    obtain ⟨qs,hq,h⟩ := h
    cases h
    have tail := ih ty.2 hq
    have xt := ty.1.1
    cases x <;> try contradiction
    rename_i a u
    have ut := (Ty.pair.inj xt).2
    cases a <;> try contradiction
    unfold decodePair at hp
    simp only [bindOK,Pure.pure,Except.pure,Except.ok.injEq] at hp
    obtain ⟨s,hs,rfl⟩ := hp
    by_cases eq : u = blank
    · subst u
      have hc : Make.slot blank = .ok civilian := rfl
      rw [hc] at hs
      cases hs
      simpa [project,filled] using tail
    · have ne : s ≠ civilian := fun e => eq (emptySlot ut (e ▸ hs))
      simp only [List.flatMap_cons,project,if_neg eq,List.cons_append,List.nil_append,
        List.mapM_cons,hs,tail]
      simp [Bind.bind,Except.bind,Pure.pure,Except.pure,filled,ne]

theorem evidence {r g xs} (h : Valid r) (load : Formal.load r allowAll = .ok (g,xs)) :
    Evidence r := by
  obtain ⟨_,ps,hp,_⟩ := load_data load
  obtain ⟨us,vs,ha,_,hl,hr,_,cmp⟩ := columns h load
  obtain ⟨ys,hd,ht,he⟩ := ordered hp
  rw [left,ha] at he
  cases he
  exact ⟨_,_,_,hp,hr,hl,decoded ht hd,cmp⟩

theorem loaded {r g xs} (h : Valid r) (load : Formal.load r allowAll = .ok (g,xs)) :
    Bridge g xs :=
  bridge load (distinct h load) (evidence h load)

/-- 只消去成功分支的额外检查义务，失败分支仍未知。 -/
theorem acceptedRaw {w g xs} (read : fromRaw w allowAll = .ok (g,xs)) :
    checked w allowAll = .fixed g (some xs) ∧ g.exactTest xs = true := by
  obtain ⟨_,_,_,⟨_,hv⟩,_,_,hl⟩ := (formal_iff _ _).mp read
  have hb := loaded hv hl
  refine ⟨?_,(bag_iff g xs hb.1).mpr hb.2⟩
  unfold checked
  rw [read]
  simp only [if_pos (show filled g.p.slots = g.p.slots ∧ xs.length = g.cards.length ∧
    (filled xs).Perm g.p.slots ∧ g.permits (g.sorted.map Prod.fst) xs = true from hb)]

end Joint.SlotRows
