import Rules.FriendlyReviewInputs
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

theorem unpack_list {α} {t : Ty} {xs : List V} {encode : α → V}
    (ok : Elements xs t) (unpack : ∀ v, Typed v t → ∃ x, v = encode x) :
    ∃ ys : List α, xs = ys.map encode := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,rfl⟩ := unpack x (ok _ (by simp))
    obtain ⟨ys,rfl⟩ := ih (fun v m => ok _ (List.mem_cons_of_mem _ m))
    exact ⟨y::ys,rfl⟩

theorem unpack_record {v} (ok : Typed v retryTableT) : ∃ r, v = Retry.row candidateT r := by
  obtain ⟨_,_,rfl,pt,opt⟩ := typed_pair ok
  obtain ⟨_,facts,rfl,n,_⟩ := typed_pair pt
  obtain ⟨ex,rfl⟩ := typed_nat n
  rcases typed_opt opt with rfl|⟨k,rfl,_⟩
  · exact ⟨⟨⟨ex,facts⟩,none⟩,rfl⟩
  · exact ⟨⟨⟨ex,facts⟩,some k⟩,rfl⟩

theorem unpack_rows {v} (ok : Typed v (seqT retryTableT)) : ∃ h, v = rowsValue h := by
  obtain ⟨xs,rfl,el⟩ := typed_many ok
  obtain ⟨h,rfl⟩ := unpack_list el (fun _ => unpack_record)
  exact ⟨h,rfl⟩

theorem unpack_offers {v} (ok : Typed v (seqT choiceT)) :
    ∃ xs : List Pair, v = .many .seq choiceT (xs.map encoded) ∧ ∀ x ∈ xs, Typed (encoded x) choiceT := by
  obtain ⟨xs,rfl,el⟩ := typed_many ok
  have each : ∀ v, Typed v choiceT → ∃ x, v = encoded x := by
    intro _ t
    obtain ⟨a,b,rfl,_⟩ := typed_pair t
    exact ⟨(a,b),rfl⟩
  obtain ⟨ys,rfl⟩ := unpack_list el each
  exact ⟨ys,rfl,fun x m => el _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

theorem item_same (param : V) (x : Pair) (vs : List V) :
    ExceptAcc (itemValues x param vs) [("候选项",encoded x),("查询",param)] := by
  apply ExceptAcc.more
  intro k ne
  rw [List.lookup_cons,show (k == "累计.候选项") = false from by simp [ne]]

/-- 每个完整候选使用自己的实质条件和边后记录。守卫单列，保留审阅原表达的短路。 -/
structure Reading where
  gate : Bool
  c : Retry.Context
  h : List Retry.Record

structure Witness (s : Snapshot) (x : Pair) (param : V) (r : Reading) : Prop where
  gate : ∀ vs, eval menuLib s (itemValues x param vs) (tested ownerExpr) = .ok (.b r.gate)
  wm : ∀ vs, eval menuLib s (itemValues x param vs) (moduleIs "WM") = .ok (.b r.c.wm)
  slot : ∀ vs, eval menuLib s (itemValues x param vs) Stock.meter = .ok (.n r.c.now.ex)
  facts : ∀ vs, eval menuLib s (itemValues x param vs) (conditions false item) = .ok r.c.now.facts
  past : ∀ vs, eval menuLib s (itemValues x param vs) (historyRows item) = .ok (rowsValue r.h)

theorem collect_read {s param x}
    (reads : Readable program.schema 200 s)
    (closed : Closed program.schema 200 menuLib)
    (p : Typed param queryT) (typed : Typed (encoded x) choiceT) :
    ∃ r, Witness s x param r := by
  have fit := extend (extend (vacuous []) "查询" p) "候选项" typed
  obtain ⟨ckGate,ckWM,ckSlot,ckFacts,ckPast⟩ := checks
  obtain ⟨ug,uw,us,uf,up⟩ := uniform
  obtain ⟨_,g,tg⟩ := eval_total reads closed fit ckGate
  obtain ⟨gate,rfl⟩ := typed_bit tg
  obtain ⟨_,w,tw⟩ := eval_total reads closed fit ckWM
  obtain ⟨wm,rfl⟩ := typed_bit tw
  obtain ⟨_,m,tm⟩ := eval_total reads closed fit ckSlot
  obtain ⟨ex,rfl⟩ := typed_nat tm
  obtain ⟨facts,f,_⟩ := eval_total reads closed fit ckFacts
  obtain ⟨_,h,th⟩ := eval_total reads closed fit ckPast
  obtain ⟨history,rfl⟩ := unpack_rows th
  exact ⟨⟨gate,⟨wm,⟨ex,facts⟩⟩,history⟩,
    fun vs => (eraseAcc ug (item_same _ _ vs)).trans g,
    fun vs => (eraseAcc uw (item_same _ _ vs)).trans w,
    fun vs => (eraseAcc us (item_same _ _ vs)).trans m,
    fun vs => (eraseAcc uf (item_same _ _ vs)).trans f,
    fun vs => (eraseAcc up (item_same _ _ vs)).trans h⟩

def selected (o : V) (r : Reading) (x : Pair) :=
  !r.gate || Retry.keep r.c r.h (Retry.ask (o.pair x.2))

theorem on_item {s x o rest r} (real : Witness s x (.pair o rest) r) (vs : List V) :
    bounds menuLib s [("查询",.pair o rest)] (v "查询") x vs =
      .ok (.b (selected o r x)) := by
  change eval menuLib s (itemValues x (.pair o rest) vs) (.cond (tested ownerExpr)
    (retryAllowed (.un .just (ownerExpr.pair item)) (.b false) item (historyRows item)) (.b true)) = _
  rw [eval.eq_6,real.gate vs,selected]
  cases hg : r.gate
  · simp only [E.b,eval.eq_1]; rfl
  · apply evaluate (kind := Retry.ask (o.pair x.2)) menu_tag (real.wm vs)
      (real.slot vs) (real.facts vs) (real.past vs)
    · rw [E.b,eval.eq_1]; rfl
    · simp [ownerExpr,item,itemValues,v,encoded,E.pair,E.first,E.second,eval.eq_2,
        eval.eq_4,eval.eq_5,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply,Binary.apply]
      rfl

structure Sample where
  tree : List V
  owner : V
  inner : V
  rows : List Pair
  readings : Pair → Reading

def Sample.raw (a : Sample) := stopV "结束" :: (a.tree ++ a.rows.map Prod.fst)
def Sample.allowed (a : Sample) (x : Pair) := selected a.owner (a.readings x) x
def Sample.rowsKept (a : Sample) :=
  stopV "结束" :: (a.tree ++ (a.rows.filter a.allowed).map Prod.fst)

structure Real (s : Snapshot) (a : Sample) : Prop where
  tree : eval sixLib s unitEnv treeMenu = .ok (.many .seq optionT a.tree)
  owner : eval sixLib s unitEnv (regular leader) = .ok (.pair a.owner a.inner)
  choices : eval menuLib s [("查询",.pair a.owner a.inner)] (offeredRows (v "查询")) =
    .ok (.many .seq choiceT (a.rows.map encoded))
  observations : ∀ x ∈ a.rows, Witness s x (.pair a.owner a.inner) (a.readings x)

theorem sample_exists {s}
    (reads : Readable program.schema 200 s)
    (closed : Closed program.schema 200 program.library) :
    ∃ a, Real s a := by
  classical
  have six := suffixClosed closed six_site
  have view := suffixClosed six menu_site
  obtain ⟨treeTy,qTy,rowsTy⟩ := actual_inputs
  obtain ⟨_,treeEq,treeOK⟩ := eval_total reads six (vacuous unitEnv) treeTy
  obtain ⟨tree,rfl,_⟩ := typed_many treeOK
  obtain ⟨param,ownerEq,typed⟩ := eval_total reads six (vacuous unitEnv) qTy
  obtain ⟨o,t,rfl,_⟩ := typed_pair typed
  obtain ⟨_,rowEq,all⟩ := eval_total reads view (extend (vacuous []) "查询" typed) rowsTy
  obtain ⟨xs,rfl,each⟩ := unpack_offers all
  have observations : ∀ x, ∃ r, x ∈ xs → Witness s x (.pair o t) r := by
    intro x
    by_cases present : x ∈ xs
    · obtain ⟨r,proof⟩ := collect_read reads view typed (each _ present)
      exact ⟨r,fun _ => proof⟩
    · exact ⟨⟨false,⟨false,⟨0,.b false⟩⟩,[]⟩,fun h => False.elim (present h)⟩
  let f := fun x => Classical.choose (observations x)
  exact ⟨⟨tree,o,t,xs,f⟩,treeEq,ownerEq,rowEq,fun x => Classical.choose_spec (observations x)⟩

theorem Sample.order (a : Sample) : a.rowsKept.Sublist a.raw :=
  List.Sublist.cons₂ _ (((List.filter_sublist).map _).append_left _)

theorem Sample.exact (a : Sample) (l : V) :
    l ∈ a.rowsKept ↔ l = stopV "结束" ∨ l ∈ a.tree ∨
      ∃ x ∈ a.rows, x.1 = l ∧ ((a.readings x).gate →
        ¬ Retry.excluded (a.readings x).c (a.readings x).h (Retry.ask (a.owner.pair x.2))) := by
  simp only [rowsKept,List.mem_cons,List.mem_append,List.mem_map,List.mem_filter,allowed,selected,
    Bool.or_eq_true,Bool.not_eq_true',Retry.keep_iff]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨x,⟨m,ok⟩,rfl⟩
    exact ⟨x,m,rfl,fun yes => ok.resolve_left (by simp [yes])⟩
  · rintro ⟨x,m,rfl,ok⟩
    refine ⟨x,⟨m,?_⟩,rfl⟩
    cases e : (a.readings x).gate
    · exact .inl rfl
    · exact .inr (ok e)

theorem Real.values {s a} (actual : Real s a) :
    eval rawLib s unitEnv sixMenu = .ok (.many .seq optionT a.raw) ∧
    eval sixLib s unitEnv sixEffective = .ok (.many .seq optionT a.rowsKept) := by
  have raw := six_raw ((same_tree s).trans actual.tree) (raw_offered actual.owner actual.choices)
  have body := select_rows (p := a.allowed) actual.choices
    (fun x m vs => on_item (actual.observations x m) vs)
  have out := apply_call menu_site actual.owner (output := .many .seq optionT
    ((a.rows.filter a.allowed).map Prod.fst)) body
  refine ⟨raw,?_⟩
  rw [sixEffective,E.cat,eval.eq_5,E.cat,eval.eq_5,actual.tree,out,endOption,finish_value]
  rfl

end Rule.Friendly.Evidence
