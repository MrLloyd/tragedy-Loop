import Protagonist.SlotRows

namespace Joint.SlotFields
open Rule Rule.Casting SlotValid SlotRelation
set_option maxHeartbeats 3000000

def keys := ["m","y","x","extra.b","extra.added"]

def covered : Nat → Library → String → Bool
  | 0, _, _ => false
  | n+1, l, k =>
    match locate k l with
    | none => false
    | some (d,ds) =>
      d.body.reads.all (fun wf => wf.1 == .now && keys.contains wf.2) &&
      d.body.links.all (covered n ds)

def Agree (r t : Row) := ∀ k ∈ keys, r.lookup k = t.lookup k

theorem visible (r : Row) (k : String) (hk : k ∈ keys) :
    (view r).now.lookup k = r.lookup k := by
  have g : (grant schema 0 .now k).isSome = true := by
    simp [keys] at hk
    rcases hk with h|h|h|h|h <;> subst k <;> rfl
  change (visibleRow schema 0 .now r).lookup k = _
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨j,u⟩ := a
    by_cases h : j = k
    · subst j; simp [visibleRow,g,List.lookup_cons]
    · unfold visibleRow at *
      simp only [List.filter_cons]
      have ne : (k == j) = false := by simp [Ne.symm h]
      split <;> simp only [List.lookup_cons,ne,ih]

def allowed (wf : Rule.View × String) := wf.1 = .now ∧ wf.2 ∈ keys

theorem expression {r t} (h : Agree r t) (l : Library) (e : E)
    (a : ∀ wf ∈ e.reads, allowed wf)
    (b : ∀ k ∈ e.links, ∀ d ds, locate k l = some (d,ds) →
      ∀ ρ, eval ds (view r) ρ d.body = eval ds (view t) ρ d.body) (ρ : Row) :
    eval l (view r) ρ e = eval l (view t) ρ e := by
  induction e generalizing ρ <;> simp only [E.links,E.reads,List.mem_append,List.mem_cons,
    forall_eq_or_imp,or_imp,forall_and,List.mem_singleton,forall_eq] at a b
  case field w k =>
    have aw : w = .now := a.1.1
    have hk : k ∈ keys := a.1.2
    subst w
    rw [eval,eval]
    change need _ ((view r).now.lookup k) = need _ ((view t).now.lookup k)
    rw [visible _ _ hk,visible _ _ hk,h k hk]
  case call k x ih =>
    rw [eval,eval,ih a b.2]
    cases hl : locate k l with
    | none => rfl
    | some p =>
      obtain ⟨d,ds⟩ := p
      simp only [b.1 d ds hl]
  all_goals rw [eval,eval]
  all_goals first
    | rfl
    | rename_i i j k; simp only [i a.1.1 b.1.1,j a.1.2 b.1.2,k a.2 b.2]
    | rename_i i j; simp only [i a.1 b.1,j a.2 b.2]
    | rename_i i; simp only [i a b]

theorem nested {r t} (h : Agree r t) (n : Nat) {l k d ds}
    (hc : covered n l k = true) (hl : locate k l = some (d,ds)) (ρ : Row) :
    eval ds (view r) ρ d.body = eval ds (view t) ρ d.body := by
  induction n generalizing l k d ds ρ with
  | zero => contradiction
  | succ n ih =>
    simp only [covered,hl,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.contains_iff] at hc
    exact expression h ds _ hc.1 (fun j hj _ _ loc => ih (hc.2 j hj) loc) ρ

theorem result {r t} (h : Agree r t) {k} (hc : covered 4 library k = true) :
    Formal.read r k = Formal.read t k := by
  unfold Formal.read query
  cases hl : locate k library with
  | none => simp [need,Bind.bind,Except.bind]
  | some p =>
    obtain ⟨d,ds⟩ := p
    simp only [need,Bind.bind,Except.bind]
    have he := nested h 4 hc hl
    unfold view at he
    simp only [he]

theorem bothReads {r t} (h : Agree r t) :
    Formal.read r "F2.槽" = Formal.read t "F2.槽" ∧
    Formal.read r "F2.自带身份" = Formal.read t "F2.自带身份" :=
  ⟨result h rfl,result h rfl⟩

theorem typed {r : Row} (h : compatibleRow r = true) {k t}
    (hk : layout.lookup k = some t) :
    ∃ v, r.lookup k = some v ∧ v.ty = t ∧ v.valid = true := by
  simp only [compatibleRow,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have eq : layout.lookup k = (r.lookup k).map V.ty := by
    rw [← h.1]
    clear h
    induction r with
    | nil => rfl
    | cons a r ih =>
      obtain ⟨j,v⟩ := a
      simp only [List.map_cons,List.lookup_cons]
      cases k == j <;> simp [ih]
  rw [eq] at hk
  cases he : r.lookup k with
  | none => rw [he] at hk; contradiction
  | some v =>
    rw [he] at hk
    exact ⟨v,rfl,Option.some.inj hk,h.2 _ (found he)⟩

theorem rulesList (vs : List V) (h : V.validItems ruleT vs = true) :
    ∃ xs, vs = xs.map (V.key "规则") ∧ vs.mapM keyOf = .ok xs := by
  induction vs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons v vs ih =>
    simp only [V.validItems,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨xs,rfl,he⟩ := ih h.2
    have ht := h.1.1
    cases v <;> try contradiction
    rename_i s k
    cases ht
    exact ⟨k::xs,rfl,by rw [List.mapM_cons,he]; rfl⟩

theorem optNat {v : V} (h : v.ty = .opt .nat) :
    ∃ b : Option Nat, v = (b.map (V.just ∘ V.n)).getD (.null .nat) := by
  cases v <;> try contradiction
  · cases h; exact ⟨none,rfl⟩
  · rename_i w; cases w <;> simp only [V.ty,Ty.opt.injEq,roleT,Ty.key.injEq,reduceCtorEq] at h
    exact ⟨some _,rfl⟩

theorem optRole {v : V} (h : v.ty = .opt roleT) :
    ∃ a : Option String, v = (a.map (V.just ∘ V.key "身份")).getD (.null roleT) := by
  cases v <;> try contradiction
  · cases h; exact ⟨none,rfl⟩
  · rename_i w; cases w <;> simp only [V.ty,Ty.opt.injEq,roleT,Ty.key.injEq,reduceCtorEq] at h
    cases h; exact ⟨some _,rfl⟩

theorem projection {r} (h : compatibleRow r = true) :
    ∃ (m y : String) (x : List String) (b : Option Nat) (added : Option String),
      Agree r (Make.fieldRow m {y,x,b,added}) ∧
      (x.map (V.key "规则")).mapM keyOf = .ok x := by
  obtain ⟨vm,hm,tm,_⟩ := typed h (k := "m") (t := scopeT) rfl
  obtain ⟨vy,hy,ty,_⟩ := typed h (k := "y") (t := ruleT) rfl
  obtain ⟨vx,hx,tx,hv⟩ := typed h (k := "x") (t := seqT ruleT) rfl
  obtain ⟨vb,hb,tb,_⟩ := typed h (k := "extra.b") (t := .opt .nat) rfl
  obtain ⟨va,ha,ta,_⟩ := typed h (k := "extra.added") (t := .opt roleT) rfl
  obtain ⟨b,rfl⟩ := optNat tb
  obtain ⟨added,rfl⟩ := optRole ta
  cases vm <;> try contradiction
  cases tm
  rename_i m _
  cases vy <;> try contradiction
  cases ty
  rename_i y _
  cases vx <;> try contradiction
  cases tx
  rename_i vs
  obtain ⟨x,rfl,he⟩ := rulesList vs (Bool.and_eq_true _ _ |>.mp hv).2
  refine ⟨m,y,x,b,added,?_,he⟩
  intro k hk
  simp [keys] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact hm
  · exact hy
  · exact hx
  · exact hb
  · exact ha

/-- 正式调用的五个实参，含两个模式匹配的默认分支。 -/
def Args (r : Row) (m : String) (p : Structure) :=
  r.lookup "m" = some (.key "模组" m) ∧
  r.lookup "y" = some (.key "规则" p.y) ∧
  (∃ vs, r.lookup "x" = some (.many .seq ruleT vs) ∧ vs.mapM keyOf = .ok p.x) ∧
  (match r.lookup "extra.b" with
    | some (.just (.n n)) => some n
    | _ => none) = p.b ∧
  (match r.lookup "extra.added" with
    | some (.just (.key _ a)) => some a
    | _ => none) = p.added

theorem arguments {r} (h : compatibleRow r = true) :
    ∃ m y x b added, let p : Structure := {y,x,b,added}
                     Args r m p ∧ Agree r (Make.fieldRow m p) := by
  obtain ⟨m,y,x,b,a,hg,he⟩ := projection h
  refine ⟨m,y,x,b,a,⟨hg "m" (by decide),hg "y" (by decide),
    ⟨_,hg "x" (by decide),he⟩,?_,?_⟩,hg⟩
  · rw [hg "extra.b" (by decide)]
    cases b <;> rfl
  · rw [hg "extra.added" (by decide)]
    cases a <;> rfl

theorem atCall {r m p} (h : compatibleRow r = true) (ha : Args r m p) :
    Agree r (Make.fieldRow m p) := by
  obtain ⟨u,y,x,b,a,⟨hm,hy,⟨vs,hv,he⟩,hb,ha'⟩,hg⟩ := arguments h
  obtain ⟨hm',hy',⟨ws,hw,hw'⟩,hb',ha''⟩ := ha
  rw [hm'] at hm
  rw [hy'] at hy
  rw [hw] at hv
  cases hm; cases hy; cases hv
  rw [hw'] at he
  cases he
  rw [hb'] at hb
  rw [ha''] at ha'
  cases hb; cases ha'
  exact hg

theorem inventory {r m p q} (h : compatibleRow r = true) (ha : Args r m p)
    (hs : Make.loadSlots m p = .ok q) :
    ∃ t vs, Formal.read r "F2.槽" = .ok (.many .seq t vs) ∧
      vs.mapM Make.slot = .ok q.slots ∧
      ∃ u given, Formal.read r "F2.自带身份" = .ok (.many .seq u given) := by
  obtain ⟨a,b⟩ := bothReads (atCall h ha)
  rw [a,b]
  unfold Make.loadSlots at hs
  repeat' first
    | rw [SlotBridge.bindOK] at hs; obtain ⟨_,_,hs⟩ := hs
    | split at hs
    | contradiction
  cases hs
  exact ⟨_,_,by assumption,by assumption,_,_,by assumption⟩

theorem decodeList {α : Type} {t : Ty} {f : V → Result α}
    (one : ∀ v : V, v.ty = t → v.valid = true → ∃ a, f v = .ok a)
    (vs : List V) (ok : V.validItems t vs = true) :
    ∃ xs, vs.mapM f = .ok xs := by
  induction vs with
  | nil => exact ⟨[],rfl⟩
  | cons v vs ih =>
    simp only [V.validItems,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨a,ha⟩ := one v ok.1.1 ok.1.2
    obtain ⟨xs,hx⟩ := ih ok.2
    exact ⟨a::xs,by rw [List.mapM_cons,ha,hx]; rfl⟩

def sourceKey : V → Result (String × Nat) := fun s => match s with
  | .pair (.key _ k) (.n n) => pure (k,n)
  | _ => throw "F2.槽 来源格式"

theorem decodeSlot (v : V) (ty : v.ty = slotT) (ok : v.valid = true) :
    ∃ s, Make.slot v = .ok s := by
  cases v <;> try contradiction
  rename_i f bag
  obtain ⟨tf,tb⟩ := Ty.pair.inj ty
  cases f <;> try contradiction
  rename_i front back
  obtain ⟨ta,tr⟩ := Ty.pair.inj tf
  cases front <;> try contradiction
  cases bag <;> try contradiction
  rename_i k t ss
  obtain ⟨rfl,rfl⟩ := Ty.many.inj tb
  have good : V.validItems sourceT ss = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).2).2
  have one : ∀ x : V, x.ty = sourceT → x.valid = true → ∃ a, sourceKey x = .ok a := by
    intro x tx hv
    clear hv
    cases x <;> try contradiction
    rename_i a n
    obtain ⟨u,w⟩ := Ty.pair.inj tx
    cases a <;> try contradiction
    cases n <;> try contradiction
    exact ⟨_,rfl⟩
  obtain ⟨xs,hx⟩ := decodeList one ss good
  obtain ⟨a,rfl⟩ := optRole tr
  cases a <;> rw [Make.slot] <;> refine ⟨_, SlotBridge.bindOK.mpr ⟨xs,hx,rfl⟩⟩

theorem loadSlots_of_reads {r m p} (h : compatibleRow r = true) (ha : Args r m p)
    {x y} (hs : Formal.read r "F2.槽" = .ok x)
    (hg : Formal.read r "F2.自带身份" = .ok y) :
    ∃ q, Make.loadSlots m p = .ok q := by
  obtain ⟨_,_,vx,tx⟩ := (SlotRows.right r x).mp hs
  have loc : locate "F2.自带身份" library =
      some (pureDef "F2.自带身份" (seqT roleT) suppliedExpr,assignment.drop 5 ++ catalog) := rfl
  have ty : y.ty = seqT roleT := ((root loc).mp hg).2.2.2.2.2
  cases x <;> try contradiction
  cases tx
  cases y <;> try contradiction
  cases ty
  obtain ⟨xs,hx⟩ := decodeList decodeSlot _ (Bool.and_eq_true _ _ |>.mp vx).2
  obtain ⟨a,b⟩ := bothReads (atCall h ha)
  rw [a] at hs
  rw [b] at hg
  unfold Formal.read at hs hg
  unfold Make.loadSlots
  simp only [hs,hg,Bind.bind,Except.bind,hx]
  exact ⟨_,rfl⟩


open SlotBridge

theorem fetchAll {ps : List (String × Slot)} (nd : (ps.map Prod.fst).Nodup)
    (ls : List (String × List Slot)) (sub : ls.map Prod.fst ⊆ ps.map Prod.fst) :
    ∃ xs, ls.mapM (fun a => fetch ps a.1) = .ok xs := by
  induction ls with
  | nil => exact ⟨[],rfl⟩
  | cons a ls ih =>
    obtain ⟨xs,hx⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    obtain ⟨⟨k,s⟩,mem,eq⟩ := List.mem_map.mp (sub (List.mem_cons_self ..))
    have e : k = a.1 := eq
    subst k
    have hf : fetch ps a.1 = .ok s := by rw [fetch,lookup_mem nd mem]; rfl
    exact ⟨s::xs,by rw [List.mapM_cons,hf,hx]; rfl⟩

theorem cardKeys (ns : List String) :
    (ns.map (V.key "卡")).mapM keyOf = .ok ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.map_cons,List.mapM_cons,ih]; rfl

/-- 未证部分限于两个公式成功、衍生卡排除和普通列读取及姓名对应。 -/
theorem load {r} (h : Valid r) {x y}
    (hs : Formal.read r "F2.槽" = .ok x)
    (hg : Formal.read r "F2.自带身份" = .ok y)
    (remaining : ∀ ns : List String,
      Formal.read r "F1.A" = .ok (.many .seq cardT (ns.map (V.key "卡"))) →
      ns.contains "临时工？" = false ∧
      ∃ ps, Formal.values r = .ok ps ∧ ps.map Prod.fst = ns.filter Make.ordinary)
    (allow : AllowSlot) : ∃ g xs, Formal.load r allow = .ok (g,xs) := by
  obtain ⟨m,y',x',b,a,ha,_⟩ := arguments h.1
  obtain ⟨q,hq⟩ := loadSlots_of_reads h.1 ha hs hg
  obtain ⟨t,vs,hr,hd,_⟩ := inventory h.1 ha hq
  obtain ⟨hm,hy,⟨ws,hw,hx⟩,hb,ha'⟩ := ha
  obtain ⟨ns,nd,hn,_⟩ := cardRead h
  obtain ⟨no,ps,hp,he⟩ := remaining ns hn
  let unit : Family (Option Nat) := Family.ofList [none]
  let g : Input := ⟨⟨ns.map (·,""),unit,unit⟩,q,allow⟩
  have names : g.names = ns := by simp [g,Input.names,Function.comp_def]
  have eq : ps.map Prod.fst = g.cards := by rw [Input.cards,names,he]
  have uniq : (ps.map Prod.fst).Nodup := by rw [he]; exact nd.filter _
  obtain ⟨xs,hf⟩ := fetchAll uniq g.sorted (by rw [eq]; exact g.order.subset)
  refine ⟨g,xs,?_⟩
  unfold Formal.load
  rw [hm,hy,hw]
  refine bindOK.mpr ⟨.key "模组" m,rfl,?_⟩
  refine bindOK.mpr ⟨.key "规则" y',rfl,?_⟩
  refine bindOK.mpr ⟨.many .seq ruleT ws,rfl,?_⟩
  refine bindOK.mpr ⟨x',hx,?_⟩
  refine bindOK.mpr ⟨q,?_,?_⟩
  · refine Eq.trans ?_ hq
    have z := congr (congrArg (fun b a => Make.loadSlots m {y := y', x := x', b, added := a}) hb) ha'
    exact z
  refine bindOK.mpr ⟨_,hr,?_⟩
  refine bindOK.mpr ⟨_,hd,?_⟩
  simp only [if_pos rfl, if_true]
  refine bindOK.mpr ⟨PUnit.unit,rfl,?_⟩
  refine bindOK.mpr ⟨_,hn,?_⟩
  refine bindOK.mpr ⟨_,cardKeys ns,?_⟩
  simp only [no,Bool.false_eq_true,if_false]
  refine bindOK.mpr ⟨PUnit.unit,rfl,?_⟩
  refine bindOK.mpr ⟨_,hp,?_⟩
  split
  · refine bindOK.mpr ⟨PUnit.unit,rfl,?_⟩
    exact bindOK.mpr ⟨_,hf,rfl⟩
  · rename_i bad; exact False.elim (bad eq)

end Joint.SlotFields
