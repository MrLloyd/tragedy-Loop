import Rules.EventKeyEntries

namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def branches : E → Bool
  | .cond _ x y => branches x && branches y
  | .call k (.var name) => name == "当事序" && (scope.map Formula.key).contains k
  | x => sameE x Event.skip

theorem menu_valid : branches Event.atStage.body = true := by decide +kernel

theorem stage_ready : AreaReady stageLib := by
  obtain ⟨a,b,c,h,l,g⟩ := tail_ready all_entries
  exact ⟨a,b,c,h,l,g⟩

theorem stage_tagged {s ids n i x out}
    (data : Frozen s ids n) (ok : branches x = true)
    (run : eval stageLib s [("当事序",.n i)] x = .ok out) :
    Tagged (.n (fresh ids n + i)) groupPath out := by
  induction x using branches.induct with
  | case1 _ a b ia ib =>
    rw [branches,Bool.and_eq_true] at ok
    rcases Event.Bound.cond_result run with yes | no
    · exact ia ok.1 yes
    · exact ib ok.2 no
  | case2 k name =>
    simp only [branches,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
    obtain ⟨d,rest,link,shape,ready⟩ := recipe_link ok.2
    have slot : eval stageLib s [("当事序",.n i)] (.var name) = .ok (.n i) := by
      rw [ok.1,eval.eq_2];rfl
    rw [Death.eval_at_call slot link] at run
    exact wrapped_tagged ready data shape run
  | case3 e _ =>
    have fallback : sameE e Event.skip = true := by
      rw [branches] at ok
      exact ok
      all_goals assumption
    rw [sameE_eq fallback] at run
    exact event_tagged stage_ready data rfl (by decide +kernel) run

theorem path_mono {P Q : V → Prop} (imp : ∀ v, P v → Q v)
    {path x} (h : InPath P path x) : InPath Q path x := by
  induction path generalizing x with
  | nil => exact imp x h
  | cons d ds ih =>
    cases d with
    | left | right => intro a b e; exact ih (h _ _ e)
    | each => intro a m; exact ih (h _ m)

def generated (ids : List Nat) (n width : Nat) (id : V) :=
  id ∈ (issued ids n width).map V.n

theorem generates {ids n width i} (ok : i < width) :
    generated ids n width (V.n (fresh ids n + i)) :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr ok,rfl⟩,rfl⟩

theorem stage_link : locate Event.atStage.key eventLib = some (Event.atStage,stageLib) := rfl

def strata := collect "段号" Event.tracksIndex Event.rowT (E.call Event.atStage.key (v "段号"))

theorem group_tagged {s ids n cells env out}
    (data : Frozen s ids n) (held : s.now.lookup "eventTracks" = some (.many .seq Event.planT cells))
    (run : eval eventLib s env strata = .ok out) :
    InPath (generated ids n cells.length) (.each::groupPath) out := by
  obtain ⟨_,_,_,src,rfl,back⟩ := Event.Routes.each_collected run
  have domain : eval eventLib s env Event.tracksIndex =
      .ok (.many .seq .nat ((List.range cells.length).map V.n)) :=
    Death.eval_at_un .range (show eval eventLib s env Event.tracks.size = .ok (.n cells.length)
      from Death.eval_at_un .len (Deal.Evidence.field_now held))
  cases Except.ok.inj (domain.symm.trans src)
  rintro y ⟨_,_,_,e,m⟩
  cases e
  obtain ⟨idx,hidx,_,call⟩ := back y m
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hidx
  obtain ⟨_,num,step⟩ := Event.Bound.call_result stage_link call
  rw [v,eval.eq_2] at num
  cases num
  exact path_mono (P := (· = V.n (fresh ids n + i)))
    (fun _ eq => eq.symm ▸ generates (List.mem_range.mp hi)) (stage_tagged data menu_valid step)

theorem product_tagged {lib s env factors t out P path}
    (each : ∀ groups, eval lib s env factors = .ok groups → InPath P (.each::.each::path) groups)
    (run : eval lib s env (Joint.product t factors) = .ok out) :
    InPath P (.each::.each::path) out := by
  rw [Joint.product,eval.eq_8] at run
  obtain ⟨_,source,r⟩ := ok_bind run
  split at r <;> try contradiction
  obtain ⟨_,ini,loop⟩ := ok_bind r
  refine accumulates (InPath P (.each::.each::path)) ?_ loop ?_
  · rw [E.one,eval.eq_4,E.empty,eval.eq_1] at ini
    cases ini
    rintro x ⟨_,_,_,eq,m⟩ y hy
    cases eq
    cases List.mem_singleton.mp m
    obtain ⟨_,_,_,e,none⟩ := hy
    cases e; contradiction
  intro a factor b mem good step row hrow z hz
  obtain ⟨_,_,_,prev,rfl,_,back⟩ := flat_trace step
  obtain ⟨_,_,_,eq,m⟩ := hrow
  cases eq
  simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at prev
  cases prev
  obtain ⟨old,prior,_,⟨_,_,_,q⟩,here⟩ := back _ m
  obtain ⟨_,_,_,inside,eq,find⟩ := Event.Routes.each_collected q
  cases eq
  simp [v,eval.eq_2,List.lookup_cons,need] at inside
  cases inside
  obtain ⟨part,hm,_,e⟩ := find row here
  rcases from_cat e hz with ⟨_,used,h⟩ | ⟨_,chosen,h⟩
  · simp [v,eval.eq_2,List.lookup_cons,need] at used
    cases used
    exact good _ ⟨_,_,_,rfl,prior⟩ z h
  · obtain ⟨_,x,rfl⟩ := Event.Bound.one_result chosen
    obtain ⟨_,_,_,eq,h⟩ := h
    cases eq
    cases List.mem_singleton.mp h
    rw [v,eval.eq_2] at x
    cases x
    exact each _ source _ ⟨_,_,_,rfl,mem⟩ _ ⟨_,_,_,rfl,hm⟩

end Rule.Source
