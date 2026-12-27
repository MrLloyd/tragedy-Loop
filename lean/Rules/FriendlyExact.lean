import Rules.FriendlyProof
namespace Rule.Friendly.Evidence
open Casting Deal Round Stock Rule.Deal.Evidence
set_option maxRecDepth 4096
def tag := Retry.formula candidateT priorT
def rowsValue (h : List Retry.Record) := V.many .seq retryTableT (h.map (Retry.row candidateT))

theorem evaluate {lib s env ds u i rise rs} {c : Retry.Context} {h : List Retry.Record}
    {kind : Retry.Intent}
    (site : locate "项目裁定.有效声明" lib = some (tag,ds))
    (wm : eval lib s env (moduleIs "WM") = .ok (.b c.wm))
    (slot : eval lib s env meter = .ok (.n c.now.ex))
    (point : eval lib s env (conditions false u) = .ok c.now.facts)
    (past : eval lib s env rs = .ok (rowsValue h))
    (pureRise : eval lib s env rise = .ok (.b kind.onlyRaise))
    (intent : eval lib s env i = .ok (Retry.opt candidateT kind.request)) :
    eval lib s env (retryAllowed i rise u rs) = .ok (.b (Retry.keep c h kind)) := by
  have arg : eval lib s env (((moduleIs "WM").pair (meter.pair (conditions false u))).pair
      ((rise.pair i).pair rs)) = .ok (Retry.input candidateT priorT c kind h) := by
    simp only [E.pair,eval.eq_5,wm,slot,point,past,pureRise,intent]
    rfl
  rw [retryAllowed,eval.eq_9,arg]
  simp only [Bind.bind,Except.bind,site]
  split <;> rename_i hLoc <;> rw [site] at hLoc <;> cases hLoc
  exact Retry.eval_allow ds s candidateT priorT c kind h

def tested (p : E) :=
  every [(f "phase").eq (txt "6"),no (isJ p),present (f "friendRejected"),
    no (both (moduleIs "WM") (lt meter (.n 30)))]
theorem test_eval {lib s env p w n seen}
    (phase : eval lib s env ((f "phase").eq (txt "6")) = .ok (.b true))
    (owner : eval lib s env (isJ p) = .ok (.b false))
    (last : eval lib s env (present (f "friendRejected")) = .ok (.b seen))
    (wm : eval lib s env (moduleIs "WM") = .ok (.b w))
    (slot : eval lib s env meter = .ok (.n n)) :
    eval lib s env (tested p) = .ok (.b (seen && !(w && decide (n < 30)))) := by
  cases w <;> cases seen <;> cases ht : decide (n < 30) <;>
    simp only [tested,every,List.foldr,both,E.b,eval.eq_6,phase,owner,last,wm,no,lt,E.n,
      eval.eq_4,eval.eq_5,slot,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,ht] <;>
    try rfl

/-- 证据取当前值与逐边值，不使用拒绝原因或已筛选的结果。 -/
structure Trace where
  c : Retry.Context
  h : List Retry.Record
  last : Bool
  clear : last = false → ∀ r ∈ h, r.refused = none

def Trace.gate (a : Trace) := a.last && !(a.c.wm && decide (a.c.now.ex < 30))
def Trace.permits (a : Trace) (k : V) := Retry.keep a.c a.h (Retry.ask k)
theorem bypass (a : Trace) (k : V) (h : a.gate = false) : a.permits k = true := by
  unfold Trace.gate at h
  simp at h
  by_cases j : a.last = true
  · obtain ⟨wm,low⟩ := h j
    simp [Trace.permits, Retry.keep, wm, low]
  · apply (Retry.keep_iff ..).mpr
    intro bad
    rcases bad with ⟨_,_,r⟩ | ⟨_,t,_,r,h⟩
    · contradiction
    have found : r ∈ a.h := List.mem_reverse.mp (List.takeWhile_subset _ h.1)
    rw [a.clear (by simpa using j) r found] at h
    cases h.2

structure Read (lib : Library) (s : Snapshot) (env : Row) (p u : E)
    (a : Trace) (k : V) : Prop where
  phase : eval lib s env ((f "phase").eq (txt "6")) = .ok (.b true)
  owner : eval lib s env (isJ p) = .ok (.b false)
  last : eval lib s env (present (f "friendRejected")) = .ok (.b a.last)
  wm : eval lib s env (moduleIs "WM") = .ok (.b a.c.wm)
  slot : eval lib s env meter = .ok (.n a.c.now.ex)
  args : eval lib s env (p.pair u) = .ok k
  facts : eval lib s env (conditions false u) = .ok a.c.now.facts
  past : eval lib s env (historyRows u) = .ok (rowsValue a.h)

theorem one_test {lib ds s env p u a k}
    (site : locate "项目裁定.有效声明" lib = some (tag,ds))
    (r : Read lib s env p u a k) :
    eval lib s env (allowCandidate p u) = .ok (.b (a.permits k)) := by
  have check : eval lib s env (tested p) = .ok (.b a.gate) :=
    test_eval r.phase r.owner r.last r.wm r.slot
  change eval lib s env (.cond (tested p)
    (retryAllowed (.un .just (p.pair u)) (.b false) u (historyRows u)) (.b true)) = _
  rw [eval.eq_6,check]
  cases hg : a.gate
  · rw [bypass a k hg]
    simp [E.b,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · apply evaluate (kind := Retry.ask k) site r.wm r.slot r.facts r.past
    · rw [E.b,eval.eq_1]; rfl
    · rw [eval.eq_4,r.args]; rfl

def permit (a : Pair → Trace) (owner : V) (x : Pair) :=
  (a x).permits (owner.pair x.2)
def blocked (a : Pair → Trace) (owner : V) (x : Pair) : Prop :=
  Retry.excluded (a x).c (a x).h (Retry.ask (owner.pair x.2))

structure Inputs (lib : Library) (s : Snapshot) (env : Row) (q : E)
    (owner : V) (xs : List Pair) (a : Pair → Trace) : Prop where
  offered : eval lib s env (offeredRows q) = .ok (.many .seq choiceT (xs.map encoded))
  project : ∀ x ∈ xs, ∀ vs,
    Read lib s (("候选项",encoded x)::("累计.候选项",.many .seq choiceT vs)::env)
      q.first (v "候选项").second (a x) (owner.pair x.2)

theorem select_exact {lib ds s env q owner xs a}
    (site : locate "项目裁定.有效声明" lib = some (tag,ds))
    (inputs : Inputs lib s env q owner xs a) :
    eval lib s env (effectiveMenu q) =
      .ok (.many .seq optionT ((xs.filter (permit a owner)).map Prod.fst)) :=
  select_rows inputs.offered (fun x m vs => one_test site (inputs.project x m vs))

theorem projected_exact (owner : V) (xs : List Pair) (a : Pair → Trace) (l : V) :
    l ∈ (xs.filter (permit a owner)).map Prod.fst ↔
     ∃ x ∈ xs, x.1 = l ∧ ¬ blocked a owner x := by
  simp only [List.mem_map,List.mem_filter,permit,Trace.permits,Retry.keep_iff,blocked]
  exact ⟨fun ⟨x,⟨m,b⟩,e⟩ => ⟨x,m,e,b⟩,fun ⟨x,m,e,b⟩ => ⟨x,⟨m,b⟩,e⟩⟩

def stopV (kind : String) := V.pair (.key "文本" kind) (.many .seq textT [])
def wizardRows (c : Retry.Context) :=
  [stopV "放弃"] ++ if Retry.keep c [] Retry.raiseOnly then [stopV "加槽"] else []

theorem wizard_exact {lib ds s env} {c : Retry.Context}
    (site : locate "项目裁定.有效声明" lib = some (tag,ds))
    (wm : eval lib s env (moduleIs "WM") = .ok (.b c.wm))
    (slot : eval lib s env meter = .ok (.n c.now.ex))
    (point : eval lib s env (conditions false active) = .ok c.now.facts) :
    eval lib s env effectiveWizard = .ok (.many .seq optionT (wizardRows c)) := by
  have x : eval lib s env (retryAllowed (.lit (.null candidateT)) (.b true) active
      (.empty .seq retryTableT)) = .ok (.b (Retry.keep c [] Retry.raiseOnly)) := by
    apply evaluate site wm slot point
    · rw [E.empty,eval.eq_1]; rfl
    · rw [E.b,eval.eq_1]; rfl
    · rw [eval.eq_1]; rfl
  rw [effectiveWizard,E.cat,eval.eq_5,eval.eq_6,x]
  cases h : Retry.keep c [] Retry.raiseOnly <;>
    simp only [wizardRows,h,Round.singleton,act,Flow.grantOne,args0,txt,E.cat,E.key,E.empty,
      E.one,E.pair,eval.eq_1,eval.eq_4,eval.eq_5] <;> rfl

theorem wizard_both (c : Retry.Context) (l : V) :
    l ∈ wizardRows c ↔ l = stopV "放弃" ∨ (l = stopV "加槽" ∧ (c.wm → c.now.ex < 30)) := by
  rw [← Retry.raise_iff c []]
  cases h : Retry.keep c [] Retry.raiseOnly <;> simp [wizardRows,h]

theorem finish_value (name : String) (lib : Library) (s : Snapshot) (env : Row) :
    eval lib s env (Round.singleton name) = .ok (.many .seq optionT [stopV name]) := by
  simp only [Round.singleton,act,Flow.grantOne,args0,txt,E.key,E.empty,E.one,E.pair,
     eval.eq_1,eval.eq_4,eval.eq_5]; rfl

def sixRows (tree : List V) (xs : List Pair) (owner : V) (a : Pair → Trace) :=
  stopV "结束" :: (tree ++ (xs.filter (permit a owner)).map Prod.fst)

def reviewFormula : Formula :=
  ⟨"G7.有效友好","查询",queryT,seqT optionT,effectiveMenu (v "查询")⟩

theorem apply_call {lib s env key ds arg value output} {d : Formula}
    (site : locate key lib = some (d,ds))
    (param : eval lib s env arg = .ok value)
    (ran : eval ds s [(d.arg,value)] d.body = .ok output) :
    eval lib s env (.call key arg) = .ok output := by
  rw [eval.eq_9,param]
  simp only [Bind.bind,Except.bind]
  split <;> rename_i hLoc <;> rw [site] at hLoc <;> cases hLoc
  exact ran

theorem six_value {lib ds tail s env tree xs a owner param}
    (site : locate "G7.有效友好" lib = some (reviewFormula,ds))
    (policy : locate "项目裁定.有效声明" ds = some (tag,tail))
    (input : eval lib s env (regular leader) = .ok param)
    (left : eval lib s env treeMenu = .ok (.many .seq optionT tree))
    (trace : Inputs ds s [("查询",param)] (v "查询") owner xs a) :
    eval lib s env sixEffective = .ok (.many .seq optionT (sixRows tree xs owner a)) := by
  have out := apply_call site input (output := .many .seq optionT
    ((xs.filter (permit a owner)).map Prod.fst)) (select_exact policy trace)
  rw [sixEffective,E.cat,eval.eq_5,E.cat,eval.eq_5,left,out,endOption,finish_value]
  rfl

theorem six_raw {lib s env tree} {xs : List Pair}
    (left : eval lib s env treeMenu = .ok (.many .seq optionT tree))
    (raw : eval lib s env (offeredRows (regular leader)) = .ok (.many .seq choiceT (xs.map encoded))) :
    eval lib s env sixMenu =
      .ok (.many .seq optionT (stopV "结束" :: (tree ++ xs.map Prod.fst))) := by
  rw [sixMenu,E.cat,eval.eq_5,E.cat,eval.eq_5,left,menu,project raw,endOption,finish_value]
  rfl

theorem six_both (owner : V) (tree : List V) (xs : List Pair) (a : Pair → Trace) (l : V) :
    l ∈ sixRows tree xs owner a ↔ l = stopV "结束" ∨ l ∈ tree ∨
      ∃ x ∈ xs, x.1 = l ∧ ¬ blocked a owner x := by
  simp only [sixRows,List.mem_cons,List.mem_append,projected_exact]

theorem six_order (owner : V) (tree : List V) (xs : List Pair) (a : Pair → Trace) :
    (sixRows tree xs owner a).Sublist (stopV "结束" :: (tree ++ xs.map Prod.fst)) :=
  List.Sublist.cons₂ _ (((List.filter_sublist).map _).append_left _)

end Rule.Friendly.Evidence
