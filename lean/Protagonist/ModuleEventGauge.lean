import Protagonist.ModuleEventReach

/-! 公共盘数字零不能独立证明存在槽。沿任意正式可达前缀对三个
    有槽配置核实，复用正向 G7 逐表达式的静态无缺槽检查。 -/
namespace Joint.ModuleSupport.Origin.Gauge
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Deal Rule.Deal.Evidence
  Rule.Round Rule.Friendly.Evidence Rule.Friendly.Evidence.Meter Rule.Casting Delta
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {lib : Library} {snap : Snapshot} {env : Row} {x : E} {v : V}
    {root s t : State} {j : Lean.Json}

def Enabled (w : Row) := ∃ m ∈ ["WM","AHR","MC"], w.lookup "m" = some (.key "模组" m)

theorem opening (mode : Enabled snap.now)
    (run : eval lib snap env initialMeter = .ok v) : v = .just (.n 0) := by
  obtain ⟨m,mem,read⟩ := mode
  have check := in_list (field_now (lib:=lib) (s:=snap) (env:=env) read) ["WM","AHR","MC"]
  rw [List.contains_iff_mem.mpr mem] at check
  rw [initialMeter,Death.eval_cond check,if_pos rfl,eval.eq_4,E.n,eval.eq_1] at run
  cases run
  rfl

theorem intact (mode : Enabled snap.now) (has : Present snap.now)
    (safe : solid x = true) (run : eval lib snap env x = .ok v) : ∃ w, v = .just w := by
  induction x generalizing env with
  | un op x ih =>
    cases op <;> try cases safe
    rw [eval.eq_4] at run
    obtain ⟨_,_,finish⟩ := ok_bind run
    cases finish;exact ⟨_,rfl⟩
  | field side k =>
    cases side <;> try cases safe
    simp [solid] at safe
    subst k
    obtain ⟨w,read⟩ := has
    rw [eval.eq_3,readAt,read] at run
    cases run;exact ⟨_,rfl⟩
  | bind k x y ih tail =>
    rw [eval.eq_7] at run
    obtain ⟨_,_,after⟩ := ok_bind run
    exact tail safe after
  | cond g x y _ yes no =>
    simp only [solid,Bool.or_eq_true,Bool.and_eq_true] at safe
    rcases safe with ⟨l,r⟩|fresh
    · rcases Rule.Event.Bound.cond_result run with hit|miss
      · exact yes l hit
      · exact no r miss
    · rw [sameE_eq fresh] at run
      exact ⟨_,opening mode run⟩
  | _ => cases safe

theorem key_body {k d rest} (found : locate k lib = some (d,rest)) : d ∈ lib ∧ d.key = k := by
  induction lib with
  | nil => cases found
  | cons entry tail ih =>
    rw [locate] at found
    split at found
    · rename_i eq
      cases found; exact ⟨List.mem_cons_self,beq_iff_eq.mp eq⟩
    · exact ⟨List.mem_cons_of_mem _ (ih found).1,(ih found).2⟩

theorem produced (mode : Enabled snap.now) (has : Present snap.now)
    (safe : Meter.checkedExpr x) (run : eval program.library snap env x = .ok v) :
    ∃ w, v = .just w := by
  cases x <;> try exact intact mode has safe run
  rename_i k arg
  rw [eval.eq_9] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rename_i d lib atKey
  obtain ⟨mem,name⟩ := key_body atKey
  have good := List.all_eq_true.mp Meter.roots d mem
  change heads.contains k = true at safe
  rw [name,safe] at good
  exact intact mode has good rest

theorem patch {n : Node} {next : Snapshot} {writes vals}
    (member : n ∈ program.nodes) (part : writes ⊆ n.effect.pre ++ n.effect.patch)
    (run : writesAt program n snap env writes = .ok vals)
    (put : install program.schema n.point snap vals = .ok next)
    (prev : Enabled snap.now → Present snap.now) : Enabled next.now → Present next.now := by
  have cont := List.all_eq_true.mp Meter.nodes _ member
  simp only [safeAt,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at cont
  have eq := writes_names (p:=program) (n:=n) (s:=snap) (env:=env) run
  rintro ⟨m,inRange,nextMode⟩
  have fixed : "m" ∉ vals.map Prod.fst := by
    rw [eq]
    intro h
    obtain ⟨y,mem,e⟩ := List.mem_map.mp h
    have valid := List.all_eq_true.mp cont.1 _ (part mem)
    simp [checkedEntry,e] at valid
  have mode := ((install_frame put).2.2 "m" (.inl fixed)).symm.trans nextMode
  obtain ⟨v,has⟩ := prev ⟨_,inRange,mode⟩
  by_cases update : "meter" ∈ writes.map Prod.fst
  · obtain ⟨⟨_,e⟩,mem,eq⟩ := List.mem_map.mp update
    simp only at eq
    subst_vars
    have selected := part mem
    have valid := List.all_eq_true.mp cont.1 _ selected
    simp [checkedEntry] at valid
    have pt := cont.2.resolve_left (fun no => Bool.false_ne_true (no.symm.trans
      (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_,selected,rfl⟩))))
    obtain ⟨hasM,hasV⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Meter.grants _ pt)
    obtain ⟨_,readM⟩ := Option.isSome_iff_exists.mp hasM
    obtain ⟨_,readV⟩ := Option.isSome_iff_exists.mp hasV
    obtain ⟨_,code,hit⟩ := written_eval run mem
    obtain ⟨w,yes⟩ := produced (snap:=restrict program.schema n.point snap)
      ⟨_,inRange,(visible_lookup readM _).trans mode⟩
      ⟨_,(visible_lookup readV _).trans has⟩ valid code
    exact ⟨_,(install_present put hit).trans (congrArg some yes)⟩
  · exact ⟨_,((install_frame put).2.2 "meter" (.inl (by rw [eq];exact update))).trans has⟩

theorem beginning (init : Flow.beginGame program extra j = .ok root)
    (valid : Enabled root.now) : Present root.now := by
  unfold Flow.beginGame at init
  obtain ⟨r,_,init⟩ := ok_bind init
  obtain ⟨vals,writes,init⟩ := ok_bind init
  obtain ⟨out,put,init⟩ := ok_bind init
  cases init
  rw [initialWrites,List.mapM_cons] at writes
  obtain ⟨_,ready,writes⟩ := ok_bind writes
  obtain ⟨_,_,writes⟩ := ok_bind writes
  cases writes
  obtain ⟨_,_,ready⟩ := ok_bind ready
  obtain ⟨v,e,d⟩ := ok_bind ready
  cases d
  obtain ⟨_,_,formed⟩ := Rule.Event.Bound.call_result gaugeLink e
  obtain ⟨m,inside,mode⟩ := valid
  have keep : allow program.schema 0 "m" = none := by decide +kernel
  have see : grant program.schema 0 .now "m" = some scopeT := by decide +kernel
  have before := ((install_frame put).2.2 "m" (.inr keep)).symm.trans mode
  have eq := opening ⟨_,inside,(visible_lookup see _).trans before⟩ formed
  exact ⟨_,(install_present (k:="meter") (value:=v) put List.mem_cons_self).trans (congrArg some eq)⟩

theorem on_path (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root t) : Enabled t.now → Present t.now := by
  induction reach with
  | initial => exact beginning init
  | extend prev edge ih =>
    obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
    obtain ⟨_,sent,_⟩ := EffectSupport.delta ran
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init prev norm lab sent
    obtain ⟨_,writes,pre⟩ := h.before
    obtain ⟨_,changes,post⟩ := h.after
    rw [h.recorded ran]
    exact patch h.node (fun _ m => List.mem_append_right _ m) changes post
      (patch h.node (fun _ m => List.mem_append_left _ m) writes pre ih)

theorem detected {r : Seed} {g : SlotRelation.Input} {d : CastStage.Digits} {p : Panel}
    (b : Real.Board r g d s.now p snap)
    (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root s) (mode : s.now.lookup "m" = some (.key "模组" r.m))
    (mc : r.m = "MC") :
    eval lib snap env ((f "meter").eq (.un .just (.n 0))) = .ok (.b (p.meter == 0)) := by
  obtain ⟨value,here⟩ := on_path init reach ⟨_,by rw [mc];decide,mode⟩
  obtain ⟨_,look,typed⟩ := b.full "meter" _ rfl
  rw [here] at look
  cases look
  rcases typed_opt typed with impossible|⟨_,eq,ty⟩
  · contradiction
  cases eq
  obtain ⟨n,rfl⟩ := typed_nat ty
  rw [b.sync.meter,gauge,here,E.eq,eval.eq_5,field_now (b.meter.trans here),eval.eq_4,E.n,eval.eq_1]
  change Except.ok (V.b ((V.just (.n n)) == .just (.n 0))) = Except.ok (V.b (n == 0))
  simp only [Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

end Joint.ModuleSupport.Origin.Gauge
