import Protagonist.SlotBridge

namespace Joint.SlotValid
open Rule Rule.Casting SlotRelation SlotBridge

def view (r : Row) := restrict schema 0 ⟨r,[],[],[]⟩
def rest := validators.map (fun (k,e) => pureDef k verdictT e) ++ assignment ++ catalog
def unitRow : Row := [("_单位",.b true)]

theorem root {σ p l s k a d ds x}
    (loc : locate k l = some (d,ds)) :
    query σ p l s k a = .ok x ↔
    check σ p l = .ok () ∧ a.valid = true ∧ a.ty = d.input ∧
    eval ds (restrict σ p s) [(d.arg,a)] d.body = .ok x ∧
    x.valid = true ∧ x.ty = d.output := by
  unfold query
  rw [bindOK]
  simp only [loc, need, bindOK, Except.ok.injEq, Prod.mk.injEq]
  cases hc : check σ p l with
  | error => simp
  | ok u =>
    cases u
    simp [Bind.bind, Except.bind]
    split
    · simp; intro hv ht; simp_all
    · cases he : eval ds (restrict σ p s) [(d.arg,a)] d.body <;> simp [Except.bind,Pure.pure,Except.pure]
      split <;> simp_all [Pure.pure,Except.pure] <;> rintro rfl
      · intro hv; simp_all
      · assumption

theorem binding {l s ρ k e b x}
    (h : eval l s ρ (.bind k e b) = .ok x) :
    ∃ y, eval l s ρ e = .ok y ∧ eval l s ((k,y)::ρ) b = .ok x := by
  rw [eval, bindOK] at h
  exact h

theorem branch {l s ρ e b c x}
    (h : eval l s ρ (.cond e b c) = .ok x) :
    (eval l s ρ e = .ok (.b true) ∧ eval l s ρ b = .ok x) ∨
    (eval l s ρ e = .ok (.b false) ∧ eval l s ρ c = .ok x) := by
  rw [eval, bindOK] at h
  obtain ⟨y,hy,h⟩ := h
  cases y <;> try contradiction
  rename_i t
  cases t
  · exact .inr ⟨hy,h⟩
  · exact .inl ⟨hy,h⟩

/-- 前置项只须返回某种 null，不能先假定它的类型就是 problemT。 -/
theorem step {l s ρ k e tail}
    (h : eval l s ρ (firstProblem ((k,e)::tail)) = .ok (.null problemT)) :
    ∃ t, eval l s ρ (expr k) = .ok (.null t) ∧
      eval l s (("诊断",.null t)::ρ) (firstProblem tail) = .ok (.null problemT) := by
  obtain ⟨y,hy,hb⟩ := binding h
  rcases branch hb with ⟨hp,hv⟩|⟨hp,ht⟩
  · simp [present,v,eval,need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure] at hv hp
    subst y
    simp [Unary.apply] at hp
  · simp [present,v,eval,need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure] at hp
    cases y <;> simp [Unary.apply] at hp
    exact ⟨_,hy,ht⟩

theorem skipChecks {l s ρ tail} (pre : List (String × E))
    (h : eval l s ρ (firstProblem (pre ++ tail)) = .ok (.null problemT)) :
    ∃ env, eval l s env (firstProblem tail) = .ok (.null problemT) := by
  induction pre generalizing ρ with
  | nil => exact ⟨ρ,h⟩
  | cons a as ih =>
    obtain ⟨_,_,ht⟩ := step h
    exact ih ht

theorem call {l s ρ k d ds} (loc : locate k l = some (d,ds)) :
    eval l s ρ (expr k) = eval ds s [(d.arg,.b true)] d.body := by
  simp [expr,E.b,eval,Bind.bind,Except.bind,Pure.pure,Except.pure]
  split <;> simp_all

def test (e : E) (field : String) :=
  E.cond e pass (problem (txt "冲突") (txt field))

theorem passed {l s ρ e field t}
    (h : eval l s ρ (test e field) = .ok (.null t)) :
    eval l s ρ e = .ok (.b true) ∧ t = problemT := by
  rcases branch h with ⟨a,b⟩|⟨_,b⟩
  · rw [pass,eval] at b
    cases b
    exact ⟨a,rfl⟩
  · unfold problem at b
    rw [eval,bindOK] at b
    obtain ⟨_,_,hb⟩ := b
    simp [Unary.apply] at hb

def castDef := pureDef "F2.角色" verdictT (test castOK "角色约束")
def allocDef := pureDef "F2.获配" verdictT (test allocationOK "槽分配")
def deps := assignment ++ catalog

/-- 前十项逐次消去诊断绑定。两个 call 各自以单位参数重建环境。 -/
theorem checks {r : Row} (h : Valid r) :
    check schema 0 library = .ok () ∧
    eval (castDef :: deps) (view r) unitRow allocationOK = .ok (.b true) ∧
    eval deps (view r) unitRow castOK = .ok (.b true) := by
  have loc : locate "F2.Valid" library =
      some (⟨"F2.Valid","未定",.opt textT,verdictT,firstProblem validators⟩,rest) := rfl
  obtain ⟨hc,_,_,he,_⟩ := (root loc).mp h.2
  change eval rest (view r) _ (firstProblem validators) = _ at he
  have order : validators = validators.take 10 ++
      [("F2.获配",allocDef.body),("F2.角色",castDef.body)] := rfl
  rw [order] at he
  obtain ⟨_,ht⟩ := skipChecks (validators.take 10) he
  obtain ⟨_,ha,ht⟩ := step ht
  obtain ⟨_,hb,_⟩ := step ht
  have la : locate "F2.获配" rest = some (allocDef,castDef :: deps) := rfl
  have lb : locate "F2.角色" rest = some (castDef,deps) := rfl
  rw [call la] at ha
  rw [call lb] at hb
  exact ⟨hc,(passed ha).1,(passed hb).1⟩

theorem reads {r : Row} (h : Valid r) :
    Formal.read r "F2.角色" = .ok (.null problemT) ∧
    Formal.read r "F2.获配" = .ok (.null problemT) := by
  obtain ⟨hc,ha,hb⟩ := checks h
  have la : locate "F2.获配" library = some (allocDef,castDef :: deps) := rfl
  have lb : locate "F2.角色" library = some (castDef,deps) := rfl
  constructor
  · apply (root lb).mpr
    refine ⟨hc,rfl,rfl,?_,rfl,rfl⟩
    change eval deps (view r) unitRow (test castOK _) = _
    unfold test
    rw [eval,hb]
    exact eval.eq_1 _ _ _ _
  · apply (root la).mpr
    refine ⟨hc,rfl,rfl,?_,rfl,rfl⟩
    change eval (castDef :: deps) (view r) unitRow (test allocationOK _) = _
    unfold test
    rw [eval,ha]
    exact eval.eq_1 _ _ _ _

theorem firstTest {l s ρ e b}
    (h : eval l s ρ (both e b) = .ok (.b true)) :
    eval l s ρ e = .ok (.b true) := by
  rcases branch h with ⟨a,_⟩|⟨_,a⟩
  · exact a
  · simp [E.b,eval,Pure.pure,Except.pure] at a

theorem distinctTest {r : Row} (h : Valid r) :
    ∃ z, eval deps (view r) unitRow slots = .ok z ∧
      eval deps (view r) (("槽表",z)::unitRow) (distinctSeq names) = .ok (.b true) := by
  obtain ⟨z,hz,ht⟩ := binding (checks h).2.2
  exact ⟨z,hz,firstTest ht⟩

def nameDef := pureDef "F1.A" (seqT cardT)
  (collect "制作卡" roster cardT (v "制作卡").first)
def afterA := catalog.drop 2

theorem nameEval (r : Row) (ρ : Row) :
    eval deps (view r) ρ names = eval afterA (view r) unitRow nameDef.body := by
  have loc : locate "F1.A" deps = some (nameDef,afterA) := rfl
  exact call loc

theorem compareNames {l s ρ e} {vs : List V}
    (h : eval l s ρ (distinctSeq e) = .ok (.b true))
    (he : eval l s ρ e = .ok (.many .seq cardT vs)) :
    Binary.apply .eq (.n vs.length)
      (.n (arrange .set (fun a b : V => decide ((Lean.toJson a).compress ≤
        (Lean.toJson b).compress)) vs).length) = .ok (.b true) := by
  unfold distinctSeq E.eq E.size at h
  rw [eval, eval, eval,eval,he] at h
  exact h

theorem found {r : Row} {k x} (h : r.lookup k = some x) : (k,x) ∈ r := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    obtain ⟨n,u⟩ := a
    by_cases he : k = n
    · subst n; simp at h; simp [h]
    · have hn : (k == n) = false := by simp [he]
      simp [List.lookup_cons,hn] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem rosterType {r : Row} (h : Valid r) {x}
    (hx : eval afterA (view r) unitRow roster = .ok x) :
    x.ty = seqT castT ∧ x.valid = true := by
  change eval _ _ _ (.field .now "roster") = _ at hx
  rw [eval] at hx
  change need _ ((visibleRow schema 0 .now r).lookup "roster") = _ at hx
  cases he : (visibleRow schema 0 .now r).lookup "roster" with
  | none => rw [he] at hx; contradiction
  | some y =>
    rw [he] at hx
    cases hx
    have m := (read_scope (found he)).2
    have hc := h.1
    simp only [compatibleRow,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
    refine ⟨?_,hc.2 _ m⟩
    have mm : ("roster",x.ty) ∈ layout := hc.1 ▸
      List.mem_map_of_mem (f := fun (k,z) => (k,z.ty)) m
    simpa [layout,extras] using mm


def addName (r : Row) (a x : V) :=
  eval afterA (view r) (("制作卡",x)::("累计.制作卡",a)::unitRow)
    ((acc "制作卡").cat (.one .seq (v "制作卡").first))

/-- 从已验证的制作行首分量追加卡键，沿用 F1.A 的实际累加器。 -/
theorem nameFold (r : Row) (xs : List V) (ok : V.validItems castT xs = true)
    (ns : List String) :
    ∃ more : List String, xs.foldlM (addName r) (.many .seq cardT (ns.map (V.key "卡"))) =
      .ok (.many .seq cardT (more.map (V.key "卡"))) := by
  induction xs generalizing ns with
  | nil => exact ⟨ns,rfl⟩
  | cons x xs ih =>
    simp only [V.validItems,Bool.and_eq_true,beq_iff_eq] at ok
    have ht := ok.1.1
    cases x <;> try contradiction
    rename_i a b
    have ha := (Ty.pair.inj ht).1
    cases a <;> try contradiction
    rename_i sort name
    have hs : sort = "卡" := Ty.key.inj ha
    subst sort
    have one : ∀ u, addName r (.many .seq cardT u) (.pair (.key "卡" name) b) =
        .ok (.many .seq cardT (u ++ [.key "卡" name])) := by
      intro u
      simp [addName,acc,v,E.cat,E.one,E.first,eval,need,List.lookup_cons,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange]
    rw [List.foldlM_cons,one]
    obtain ⟨ms,hm⟩ := ih ok.2 (ns ++ [name])
    simp only [List.map_append,List.map_cons,List.map_nil] at hm
    exact ⟨ms,hm⟩

theorem nameKeys {r : Row} (h : Valid r) :
    ∃ ns : List String, eval afterA (view r) unitRow nameDef.body =
      .ok (.many .seq cardT (ns.map (V.key "卡"))) := by
  obtain ⟨z,_,ht⟩ := distinctTest h
  unfold distinctSeq E.eq E.size at ht
  rw [eval,bindOK] at ht
  obtain ⟨_,hl,_⟩ := ht
  rw [eval, bindOK] at hl
  obtain ⟨x,hx,_⟩ := hl
  rw [nameEval] at hx
  change eval _ _ _ (.fold _ _ roster _ _) = _ at hx
  rw [eval,bindOK] at hx
  obtain ⟨y,hy,body⟩ := hx
  obtain ⟨ty,ok⟩ := rosterType h hy
  cases y <;> try contradiction
  rename_i k t xs
  obtain ⟨rfl,rfl⟩ := Ty.many.inj ty
  rw [V.valid] at ok
  have vi := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨ns,hm⟩ := nameFold r xs vi.2 []
  refine ⟨ns,?_⟩
  change eval _ _ _ (.fold _ _ roster (.lit _) _) = _
  rw [eval,hy,eval]
  exact hm

/-- 原始合法性已保证完整名单无重复，这里不要求求解器加载成功。 -/
theorem cardRead {r : Row} (h : Valid r) :
    ∃ ns : List String, ns.Nodup ∧
      Formal.read r "F1.A" = .ok (.many .seq cardT (ns.map (V.key "卡"))) ∧
      ∀ g : Input, g.names = ns → Distinct r g := by
  obtain ⟨ns,he⟩ := nameKeys h
  have loc : locate "F1.A" library = some (nameDef,afterA) := rfl
  have hr : Formal.read r "F1.A" = .ok (.many .seq cardT (ns.map (V.key "卡"))) := by
    refine (root loc).mpr ⟨(checks h).1,rfl,rfl,he,?_,rfl⟩
    simp [V.valid,cardT,V.ty]
  obtain ⟨z,_,ht⟩ := distinctTest h
  have cmp := compareNames ht ((nameEval r (("槽表",z)::unitRow)).trans he)
  refine ⟨ns,?_,hr,?_⟩
  · let vs := ns.map (V.key "卡")
    let le := fun a b : V => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress)
    have len : vs.length = (Space.uniq (vs.mergeSort le)).length := by
      simpa [Binary.apply,arrange,vs,le] using cmp
    have perm := List.mergeSort_perm vs le
    have eq := (uniq_sub _).eq_of_length (len.symm.trans perm.length_eq.symm)
    have nd := Space.nodup_uniq (vs.mergeSort le)
    rw [eq] at nd
    have keys := perm.nodup nd
    unfold vs at keys
    rw [List.Nodup,List.pairwise_map] at keys
    exact keys.imp (fun ne e => ne (congrArg _ e))
  · intro g hg
    unfold Distinct
    rw [hg]
    exact ⟨hr,cmp⟩

def keyOf : V → Result String
  | .key _ a => .ok a
  | _ => .error "键格式"

theorem loadNames {r : Row} {allow : AllowSlot} {g : Input} {xs : List Slot}
    (h : Formal.load r allow = .ok (g,xs)) :
    ∃ t vs, Formal.read r "F1.A" = .ok (.many .seq t vs) ∧
      vs.mapM keyOf = .ok g.names := by
  unfold Formal.load at h
  repeat' first
    | rw [bindOK] at h; obtain ⟨_,_,h⟩ := h
    | split at h
    | contradiction
  cases h
  subst_vars
  refine ⟨_,_,by assumption,?_⟩
  simp [Input.names,List.map_map,Function.comp_def]
  assumption

theorem distinct {r : Row} {allow : AllowSlot} {g : Input} {xs : List Slot}
    (h : Valid r) (load : Formal.load r allow = .ok (g,xs)) :
    Distinct r g := by
  obtain ⟨ns,_,hn,hd⟩ := cardRead h
  obtain ⟨t,vs,hr,hm⟩ := loadNames load
  rw [hn] at hr
  cases hr
  have eq := mapped hm
  simp [List.map_map,Function.comp_def,keyOf,Except.toOption] at eq
  exact hd g eq

/-- 两个掩码比较的是同类型的整袋，原列仍分别保留。 -/
theorem masks {l s ρ a b}
    (h : eval l s ρ ((mask a).eq (mask b)) = .ok (.b true)) :
    ∃ i j t us vs, eval l s ρ a = .ok (.many i t us) ∧
      eval l s ρ b = .ok (.many j t vs) ∧
      Binary.apply .eq (.pack .bag t us) (.pack .bag t vs) = .ok (.b true) := by
  unfold E.eq mask at h
  rw [eval,bindOK] at h
  obtain ⟨x,hx,h⟩ := h
  rw [bindOK] at h
  obtain ⟨y,hy,h⟩ := h
  rw [eval,bindOK] at hx hy
  obtain ⟨u,hu,ux⟩ := hx
  obtain ⟨w,hw,wy⟩ := hy
  cases u <;> try contradiction
  cases w <;> try contradiction
  simp only [Unary.apply,Except.ok.injEq] at ux wy
  subst x y
  have eq := h
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq,beq_iff_eq,V.pack,V.many.injEq] at eq
  obtain ⟨_,ht,_⟩ := eq
  subst_vars
  exact ⟨_,_,_,_,_,hu,hw,h⟩

theorem allocation {r : Row} (h : Valid r) :
    ∃ i j t us vs,
      eval (castDef :: deps) (view r) unitRow allocationRows = .ok (.many i t us) ∧
      eval deps (view r) unitRow slots = .ok (.many j t vs) ∧
      Binary.apply .eq (.pack .bag t us) (.pack .bag t vs) = .ok (.b true) := by
  obtain ⟨guard,rows,shape,left⟩ := allocation_shape
  have ha := (checks h).2.1
  rw [shape] at ha
  obtain ⟨z,hz,hb⟩ := binding ha
  rcases branch hb with ⟨_,he⟩|⟨_,hf⟩
  · obtain ⟨i,j,t,us,vs,hu,hv,eq⟩ := masks he
    simp [v,eval,need,List.lookup_cons] at hv
    subst z
    refine ⟨i,j,t,us,vs,?_,?_,eq⟩
    · rw [left,eval,hz]
      exact hu
    · have loc : locate "F2.槽" (castDef :: deps) =
          some (pureDef "F2.槽" (seqT slotT) slotExpr, assignment.drop 4 ++ catalog) := rfl
      have loc' : locate "F2.槽" deps =
          some (pureDef "F2.槽" (seqT slotT) slotExpr, assignment.drop 4 ++ catalog) := rfl
      change eval _ _ _ (expr "F2.槽") = _ at hz ⊢
      rw [call loc] at hz
      rw [call loc']
      exact hz
  · simp [E.b,eval,Pure.pure,Except.pure] at hf

theorem parsed {j : Lean.Json} {r : Row} (h : parse j = .ok r) :
    decode j = .ok r ∧ Formal.read r "F2.角色" = .ok (.null problemT) ∧
    Formal.read r "F2.获配" = .ok (.null problemT) ∧
    ∀ {allow g xs}, Formal.load r allow = .ok (g,xs) → Distinct r g ∧ g.cards.Nodup := by
  obtain ⟨hd,hv⟩ := (legal_iff j r).mp h
  exact ⟨hd,(reads hv).1,(reads hv).2,fun hl =>
    ⟨distinct hv hl,distinct_cards (distinct hv hl)⟩⟩

end Joint.SlotValid
