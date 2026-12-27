import Finite.Event
import Finite.DeathPlot

/-! G8.段列 和 G8.单轨 的原式求值。对任意当事项、任意段列成立。
    只使用目录和共享式的地址条件，无求值成功假设。 -/
namespace Rule.Event
open Casting Death

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev PlanRow := String × String × Nat
def codeV (k : String) := V.key "事件" k
def stageV (x : Stage) := V.pair (codeV x.1) (.n x.2)
def planV (xs : Schedule) := V.many .seq stageT (xs.map stageV)
def chooseRow (k : String) (prev : Schedule) (r : PlanRow) :=
  if r.1 == k then schedule r else prev
def query (k : String) := catalogue.foldl (chooseRow k) []
def routeV (k : Option String) := (k.map (V.just ∘ codeV)).getD (.null eventT)
def argV (xs : Schedule) (k : Option String) := V.pair (planV xs) (routeV k)

private theorem row_eq (r : PlanRow) :
    directoryRow r = .pair (codeV r.1) (planV (schedule r)) := by
  simp [directoryRow,planV,schedule,scheduled,List.map_map,Function.comp_def,stageV,codeV]

private def findOne := E.cond ((v "事件段").first.eq (v "索引"))
  (v "事件段").second (v "命中.事件段")
private theorem find_step (lib : Library) (s : Snapshot) (k : String) (x : PlanRow)
    (acc : Schedule) :
    eval lib s [("事件段",directoryRow x),("命中.事件段",planV acc),("索引",codeV k)] findOne =
    .ok (planV (chooseRow k acc x)) := by
  rw [row_eq]
  have h : eval lib s [("事件段",.pair (codeV x.1) (planV (schedule x))),
      ("命中.事件段",planV acc),("索引",codeV k)] ((v "事件段").first.eq (v "索引")) =
      .ok (.b (x.1 == k)) := by
    rw [← key_test "事件"]
    simp only [E.eq,E.first,v,eval]
    rfl
  unfold findOne chooseRow
  rw [eval_cond h]
  cases (x.1 == k) <;> simp only [E.second,v,eval] <;> rfl

private theorem find_many (lib : Library) (s : Snapshot) (k : String) (rs : List PlanRow)
    (acc : Schedule) :
    (rs.map directoryRow).foldlM (fun a x => eval lib s
      [("事件段",x),("命中.事件段",a),("索引",codeV k)] findOne) (planV acc) =
    .ok (planV (rs.foldl (chooseRow k) acc)) := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.foldlM_cons,List.foldl_cons,find_step]
    exact ih _

private theorem plans_for (lib : Library) (s : Snapshot) (k : String) (rs : List PlanRow) :
    eval lib s [("索引",codeV k)] (.fold "事件段" "命中.事件段"
      (.lit (.many .seq (.pair eventT planT) (rs.map directoryRow))) noPlan findOne) =
    .ok (planV (rs.foldl (chooseRow k) [])) := by
  simp only [noPlan,E.empty,eval]
  exact find_many lib s k rs []

theorem plans_exact (lib : Library) (s : Snapshot) (k : String) :
    eval lib s [("索引",codeV k)] plans.body = .ok (planV (query k)) :=
  plans_for lib s k catalogue

theorem result_origin (k : String) (rows : List PlanRow) (acc : Schedule) :
    rows.foldl (chooseRow k) acc = acc ∨
      ∃ r ∈ rows, r.1 = k ∧ rows.foldl (chooseRow k) acc = schedule r := by
  induction rows generalizing acc with
  | nil => exact .inl rfl
  | cons r rs ih =>
    rw [List.foldl_cons]
    rcases ih (chooseRow k acc r) with same | ⟨a,ha,hk,hq⟩
    · rw [same]
      unfold chooseRow
      split
      · rename_i h
        exact .inr ⟨r,by simp,beq_iff_eq.mp h,rfl⟩
      · exact .inl rfl
    · exact .inr ⟨a,List.mem_cons_of_mem _ ha,hk,hq⟩

theorem collect_many {α : Type} (lib : Library) (s : Snapshot) (env : Row)
    (name : String) (t : Ty) (term : E) (a b : α → V)
    (different : name ≠ "累计." ++ name) (xs : List α) (pre : List V)
    (resolve : ∀ x ∈ xs, ∀ rev : List V,
      eval lib s ((name,a x)::("累计." ++ name,.many .seq t rev)::env) term = .ok (b x)) :
    (xs.map a).foldlM (fun r u => eval lib s ((name,u)::("累计." ++ name,r)::env)
      ((acc name).cat (.one .seq term))) (.many .seq t pre) =
    .ok (.many .seq t (pre ++ xs.map b)) := by
  induction xs generalizing pre with
  | nil => simp; rfl
  | cons x xs ih =>
    have hv : eval lib s ((name,a x)::("累计." ++ name,.many .seq t pre)::env)
        (acc name) = .ok (.many .seq t pre) := by
      have d : ("累计." ++ name == name) = false := by simp [Ne.symm different]
      simp [acc,v,eval,List.lookup,d,need]
    have ht := eval_at_un (.one .seq) (resolve x (by simp) pre)
    have he : eval lib s ((name,a x)::("累计." ++ name,.many .seq t pre)::env)
        ((acc name).cat (.one .seq term)) = .ok (.many .seq t (pre ++ [b x])) := by
      unfold E.cat E.one
      rw [eval_at_bin .append hv ht]
      rfl
    simp only [List.map_cons,List.foldlM_cons,he]
    rw [show pre ++ b x :: xs.map b = (pre ++ [b x]) ++ xs.map b by simp]
    exact ih (pre ++ [b x]) (fun y hy => resolve y (List.mem_cons_of_mem x hy))

theorem collect_exact {α : Type} {lib : Library} {s : Snapshot} {env : Row}
    (name : String) (t : Ty) (term : E) (a b : α → V)
    (different : name ≠ "累计." ++ name) (xs : List α) {src : E} {u : Ty}
    (cells : eval lib s env src = .ok (.many .seq u (xs.map a)))
    (resolve : ∀ x ∈ xs, ∀ pre : List V,
      eval lib s ((name,a x)::("累计." ++ name,.many .seq t pre)::env) term = .ok (b x)) :
    eval lib s env (collect name src t term) = .ok (.many .seq t (xs.map b)) := by
  have init : eval lib s env (.empty .seq t) = .ok (.many .seq t []) := by rw [E.empty,eval];rfl
  unfold collect flat
  rw [eval_at_fold cells init]
  exact collect_many lib s env name t term a b different xs [] resolve

theorem index_exact {lib : Library} {s : Snapshot} {env : Row}
    {src index d : E} {t : Ty} {xs : List V} {i : Nat} {defaultValue : V}
    (cells : eval lib s env src = .ok (.many .seq t xs))
    (ix : eval lib s env index = .ok (.n i))
    (empty : eval lib s env d = .ok defaultValue) :
    eval lib s env (atIndex src index d) = .ok (xs[i]?.getD defaultValue) := by
  have h : eval lib s env (.bin .index src index) =
      .ok ((xs[i]?.map V.just).getD (.null t)) := eval_at_bin .index cells ix
  unfold atIndex Casting.get
  rw [eval_at_bin .getD h empty]
  cases xs[i]? <;> rfl

private def suffixAt (xs : Schedule) (i : Nat) : V :=
  (xs.map stageV)[i+1]?.getD (stageV ("",0))

private theorem suffix_map (xs : Schedule) :
    (List.range (xs.length - 1)).map (suffixAt xs) = xs.tail.map stageV := by
  cases xs with
  | nil => rfl
  | cons k xs =>
    apply List.ext_getElem
    · simp
    · intro i left right
      have hi : i < xs.length := by simpa using right
      simp [suffixAt,hi]

private def restExpr := withoutHead (v "轨").first stageT (missing.pair (.n 0))
theorem pending_raw (lib : Library) (s : Snapshot) (xs : Schedule) (key : V) :
    eval lib s [("轨",V.pair (planV xs) key)] restExpr = .ok (planV xs.tail) := by
  let env := [("轨",V.pair (planV xs) key)]
  have hx : eval lib s env (v "轨").first = .ok (planV xs) := by
    simp only [env,E.first,v,eval]
    rfl
  have len : eval lib s env (v "轨").first.size = .ok (.n xs.length) := by
    unfold E.size
    rw [eval_at_un .len hx]
    simp [planV,Unary.apply]
  have num : eval lib s env (sub (v "轨").first.size (.n 1)) = .ok (.n (xs.length - 1)) :=
    eval_at_bin .sub len (show eval lib s env (.n 1) = .ok (.n 1) by rw [E.n,eval]; rfl)
  have domain : eval lib s env (.un .range (sub (v "轨").first.size (.n 1))) =
      .ok (.many .seq .nat ((List.range (xs.length - 1)).map V.n)) := eval_at_un .range num
  unfold restExpr withoutHead planV
  rw [← suffix_map]
  apply collect_exact _ _ _ V.n (suffixAt xs) (by decide) _ domain
  intro i _ pre
  let context := [("余下",V.n i),("累计.余下",V.many .seq stageT pre),("轨",V.pair (planV xs) key)]
  have hx' : eval lib s context (v "轨").first = .ok (planV xs) := by
    simp only [context,E.first,v,eval]
    rfl
  have hi : eval lib s context (Deal.inc (v "余下")) = .ok (.n (i+1)) := by
    simp only [context,Deal.inc,E.n,v,eval]
    rfl
  have hd : eval lib s context (missing.pair (.n 0)) = .ok (stageV ("",0)) := by
    simp only [context,E.pair,E.n,missing,event,E.key,eval]
    rfl
  exact index_exact hx' hi hd

theorem pending_exact (lib : Library) (s : Snapshot) (xs : Schedule) (key : Option String) :
    eval lib s [("轨",argV xs key)] restExpr = .ok (planV xs.tail) := pending_raw lib s xs (routeV key)

def inserted : Option String → Schedule
  | none => []
  | some k => query k

def admissible : Schedule → Option String → Prop
  | _,none => True
  | [],some _ => False
  | x::_,some k => (x.1,k) ∈ calls
def firstKey (xs : Schedule) := (xs.headD ("",0)).1
def enabledLink (xs : Schedule) (k : Option String) :=
  (calls.map callRow).contains (.pair (codeV (firstKey xs)) (routeV k))
def inferred (xs : Schedule) (k : Option String) := if enabledLink xs k then k else none
def successor (xs : Schedule) (k : Option String) := inserted (inferred xs k) ++ xs.tail
private def extraExpr :=
  let chosen := (v "轨").second
  E.cond invocation (plan (Casting.get chosen missing)) noPlan

private theorem fits_link (xs : Schedule) (k : String) :
    enabledLink xs (some k) = true ↔ (firstKey xs,k) ∈ calls := by
  simp [enabledLink,routeV,codeV,List.mem_map,callRow]

theorem inferred_ok (xs : Schedule) (k : Option String) :
    admissible xs (inferred xs k) := by
  rw [inferred]
  split
  · rename_i h
    cases k with
    | none => cases xs <;> trivial
    | some k =>
      have edge := (fits_link _ _).mp h
      cases xs with
      | nil =>
        have src : "" ∈ callSources := List.mem_map.mpr ⟨_,edge,rfl⟩
        exact False.elim ((by decide : "" ∉ callSources) src)
      | cons => exact edge
  · cases xs <;> trivial

theorem valid_inserted {xs : Schedule} {k : Option String} (h : admissible xs k) :
    inferred xs k = k := by
  unfold inferred
  cases k with
  | none => simp
  | some k =>
    cases xs with
    | nil => exact False.elim h
    | cons a as => exact if_pos ((fits_link (a::as) k).mpr h)

/-- 对两个实际选择表的每一行，包括教主第二遍，选出的子列一定插到原余段之前。 -/
theorem alternative_inserted (route : BranchSet) (member : route ∈ [plotOptions,dreamOptions])
    {title k ts} (selected : (title,k,ts) ∈ route.alternatives) (i : Nat) (tail : Schedule) :
    successor ((route.source,i)::tail) (some k) = query k ++ tail := by
  have link : (route.source,k) ∈ calls :=
    List.mem_flatMap.mpr ⟨route,member,List.mem_map.mpr ⟨_,selected,rfl⟩⟩
  rw [successor,valid_inserted (xs := (route.source,i)::tail) (k := some k) link]
  rfl

private theorem invocation_exact (lib : Library) (s : Snapshot) (xs : Schedule) (k : Option String) :
    eval lib s [("轨",argV xs k)] invocation = .ok (.b (enabledLink xs k)) := by
  cases xs <;>
    simp only [invocation,E.has,E.pair,E.first,E.second,E.n,missing,event,E.key,head,Casting.get,
      nth,v,eval] <;> rfl

theorem insert_exact {lib ds : Library} (s : Snapshot) (xs : Schedule) (k : Option String)
    (address : locate plans.key lib = some (plans,ds)) :
    eval lib s [("轨",argV xs k)] extraExpr = .ok (planV (inserted (inferred xs k))) := by
  unfold extraExpr inferred
  rw [eval_cond (invocation_exact _ _ _ _)]
  split
  · rename_i h
    cases k with
    | none => simp [enabledLink,callRow,routeV,List.mem_map] at h
    | some k =>
      let env := [("轨",argV xs (some k))]
      have hk : eval lib s env (Casting.get (v "轨").second missing) = .ok (codeV k) := by
        simp only [Casting.get,E.second,v,missing,event,E.key,eval,env]
        rfl
      exact (eval_at_call hk address).trans (plans_exact ds s k)
  ·
    change eval lib s _ noPlan = _
    rw [noPlan,E.empty,eval]
    rfl

theorem advance_exact {lib ds : Library} (s : Snapshot) (xs : Schedule) (k : Option String)
    (address : locate plans.key lib = some (plans,ds)) :
    eval lib s [("轨",argV xs k)] advanceOne.body = .ok (planV (successor xs k)) := by
  change eval lib s _ (E.bin .append extraExpr restExpr) = _
  rw [eval_at_bin .append (insert_exact s xs k address) (pending_exact lib s xs k)]
  simp only [planV,successor,List.map_append]
  rfl

theorem advance_relation {xs : Schedule} {k : Option String} :
    Advance xs (successor xs k) := by
  have h := inferred_ok xs k
  unfold successor
  generalize inferred xs k = y at *
  cases y with
  | none =>
    cases xs with
    | nil => exact .idle
    | cons a as => exact .next _ _
  | some k =>
    cases xs with
    | nil => exact False.elim h
    | cons a as =>
      change Advance (a::as) (query k ++ as)
      rcases result_origin k catalogue [] with empty | ⟨r,hr,hk,hq⟩
      · rw [show query k = [] from empty]
        exact .next _ _
      · rw [show query k = schedule r from hq]
        exact .delegated _ (by rw [hk]; exact h) hr

theorem evaluated_decrease {lib ds : Library} (s : Snapshot) (xs : Schedule) (k : Option String)
    (address : locate plans.key lib = some (plans,ds)) :
    ∃ ys, eval lib s [("轨",argV xs k)] advanceOne.body = .ok (planV ys) ∧
      Advance xs ys ∧ cost ys ≤ cost xs - 1 :=
  ⟨_,advance_exact s xs k address,advance_relation,decreases advance_relation⟩

end Rule.Event
