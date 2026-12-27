import Finite.EventTracks
import Rules.Invariant

/-! G8 入口与余段对 F8 的段序投影，适用于并行来源和中断。 -/
namespace Rule.Event

def Valid (x : Stage) :=
  (∃ r ∈ catalogue, x.1 = r.1 ∧ x.2 < r.2.2) ∨ x = ("",0)
def LegalPlan (xs : Schedule) := ∀ x ∈ xs, Valid x

theorem valid_schedule {r : PlanRow} (hr : r ∈ catalogue) : LegalPlan (schedule r) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact .inl ⟨r,hr,rfl,List.mem_range.mp hi⟩

theorem valid_query (k : String) : LegalPlan (query k) := by
  rcases result_origin k catalogue [] with h | ⟨r,hr,_,eq⟩
  · rw [show query k = [] from h]
    intro x hx
    contradiction
  · rw [show query k = schedule r from eq]
    exact valid_schedule hr

theorem legal_cat {a b : Schedule} (ha : LegalPlan a) (hb : LegalPlan b) :
    LegalPlan (a ++ b) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (ha x) (hb x)

theorem valid_begin {xs} (h : Begin xs) : LegalPlan xs := by
  cases h with
  | once hr => exact valid_schedule hr
  | twice hr => exact legal_cat (valid_schedule hr) (valid_schedule hr)
  | emptyEffect =>
    intro x hx
    exact .inr (List.mem_singleton.mp hx)

theorem valid_next {xs} (h : LegalPlan xs) (key : Option String) :
    LegalPlan (successor xs key) := by
  apply legal_cat
  · cases inferred xs key with
    | none => intro x hx; contradiction
    | some k => exact valid_query k
  · exact fun x hx => h _ (List.mem_of_mem_tail hx)

theorem trace_legal {xs n} (h : Trace n xs) : ∀ x ∈ xs, LegalPlan x := by
  induction h with
  | initial ok => exact fun x hx => valid_begin (ok x hx)
  | step _ paired ih =>
    intro y hy
    obtain ⟨x,hx,a⟩ := predecessor paired _ hy
    have v := ih x hx
    cases a with
    | idle => exact v
    | next _ _ => exact fun x hx => v _ (List.mem_cons_of_mem _ hx)
    | delegated _ _ legal =>
      exact legal_cat (valid_schedule legal) (fun x hx => v _ (List.mem_cons_of_mem _ hx))

theorem bounds_of_plans {r : Row} {xs : List Schedule}
    (registered : Invariant.items r "eventTracks" = xs.map planV)
    (ok : ∀ x ∈ xs, LegalPlan x) : Invariant.StageBounds r := by
  intro track present ss shape e member
  rw [registered] at present
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp present
  cases shape
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp member
  rcases ok x hx a ha with ⟨⟨k,title,limit⟩,row,eq,small⟩ | rfl
  · exact .inl ⟨k,title,limit,a.2,row,small,by simp [stageV,codeV,eq]⟩
  · exact .inr rfl

theorem trace_bounds {r : Row} {xs n}
    (h : Trace n xs) (registered : r.lookup "eventTracks" = some (.many .seq planT (xs.map planV))) :
    Invariant.StageBounds r :=
  bounds_of_plans (by rw [Invariant.items,registered]) (trace_legal h)

/-- 任意表键的插入保持段序约束。即使不具备合法调用证明也不能写出表外段。 -/
theorem bounds_preserved {r r' : Row} {ms : List Motion}
    (pre : r.lookup "eventTracks" = some (tracksV ms))
    (post : r'.lookup "eventTracks" = some (outputV ms))
    (h : Invariant.StageBounds r) : Invariant.StageBounds r' := by
  apply bounds_of_plans (xs := ms.map Motion.after)
  · simp [Invariant.items,post,outputV,List.map_map]
  intro x hx
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
  apply valid_next
  intro a ha
  have row : planV m.before ∈ Invariant.items r "eventTracks" := by
    simp only [Invariant.items,pre,tracksV]
    exact List.mem_map.mpr ⟨m,hm,rfl⟩
  have z := h _ row _ rfl (stageV a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rcases z with ⟨k,t,n,i,reg,small,e⟩ | e
  · simp [stageV,codeV] at e
    exact .inl ⟨(k,t,n),reg,e.1,e.2.symm ▸ small⟩
  · simp [stageV,codeV] at e
    exact .inr (Prod.ext e.1 e.2)

end Rule.Event
