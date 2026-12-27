import Rules.EventRequestsEntry

/-! G8 发生、调用与嵌套调用共同的请求来源。先在各段筛选表中证明每行有效，
    再依实际选取、同点提交与增加列投影，回溯至相同的冻结读取。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Source Agree Round
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace Issue

theorem groups {s env out} (ready : Scope s.now)
    (run : eval eventLib s env strata = .ok out) :
    InPath (Plain s.now) (.each::trackPath) out := by
  obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected run
  rintro y ⟨_,_,_,e,m⟩
  cases e
  obtain ⟨_,_,_,call⟩ := back y m
  obtain ⟨_,_,step⟩ := Event.Bound.call_result stage_link call
  exact stage_ok ready menu_valid step

theorem chosen {s env q xs} (ready : Scope s.now)
    (pick : Event.Evidence.Pick q) (selected : eval program.library s env q = .ok xs) :
    InPath (Plain s.now) trackPath xs := by
  rcases pick with offered | rfl
  · rcases event_pick offered selected with rfl|⟨_,table,m⟩
    · rintro x ⟨_,_,_,eq,h⟩
      cases eq; contradiction
    change eval program.library s env (expr "G8.组合") = _ at table
    rw [expr,eval.eq_9,actual_table] at table
    obtain ⟨a,_,run⟩ := ok_bind table
    change eval eventLib s [("_单位",a)] Event.table.body = _ at run
    unfold Event.table pureDef at run
    obtain ⟨_,_,source,seen,_⟩ := kept run m
    exact product_tagged (factors := strata) (fun _ r => groups ready r) source xs seen
  · rw [Event.isolationChoice,eval.eq_7] at selected
    obtain ⟨table,_,row⟩ := ok_bind selected
    change eval program.library s (("已选路径",table)::env)
      (collect "各自" Event.othersByActor Event.partT Event.Routes.item) = _ at row
    obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected row
    rintro part ⟨_,_,_,eq,hit⟩
    cases eq
    obtain ⟨_,_,_,item⟩ := back part hit
    have link : LiveLink program.library := ⟨_,_,rfl,rfl,rfl⟩
    exact audit_ok (path:=slotPath) link ready (any_env _ _) (by decide +kernel) item

theorem project {lib s env xs out P}
    (good : InPath P trackPath xs) (held : s.now.lookup "eventSelected" = some xs)
    (run : eval lib s env (Event.projectAll Event.chosenItems 0 countT) = .ok out) :
    InPath P line out := by
  intro x m
  obtain ⟨_,_,_,rows,parts,inside,proj,hm⟩ := from_each (i := "并项") (a := "累计.并项")
    (t:=countT) (by decide) run m
  obtain ⟨_,_,_,e,rfl,back⟩ := Event.Routes.each_collected parts
  cases Except.ok.inj ((field_now held).symm.trans e)
  obtain ⟨_,_,_,eq,hit⟩ := inside
  cases eq
  obtain ⟨item,h,_,read⟩ := back _ hit
  have ok := good item ⟨_,_,_,rfl,h⟩
  rw [E.second,eval.eq_4,v,eval.eq_2] at read
  change Unary.apply .snd item = _ at read
  cases item <;> try contradiction
  cases read
  have valid := ok _ _ rfl
  change eval _ _ _ (v "并项").first = _ at proj
  have result : InPath P line rows := by
    refine unleft ?_ proj
    intro _ used
    rw [v,eval.eq_2] at used
    cases used
    exact valid
  exact result x hm
end Issue

theorem event_issued {c first s t l n v}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pos : Invariant.Position s.now)
    (norm : normalize program s = .ok (some n)) (valid : l ∈ n.labels)
    (run : execute program s n l = .ok t)
    (here : n.node.key ∈ (List.range Event.stageCount).map (Event.address "七段"))
    (_written : "adds" ∈ n.node.effect.patch.map Prod.fst) (read : t.now.lookup "adds" = some v) :
    Certified t.now v := by
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  obtain ⟨env,_,bound,_⟩ := executed_event run
  obtain ⟨i,hi,key⟩ := List.mem_map.mp here
  obtain ⟨_,patch,q,pre,pick⟩ := Event.Evidence.choice_data mem key.symm (List.mem_range.mp hi)
  have entry : ("adds",Event.projectAll Event.chosenItems 0 countT) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨6,rfl⟩
  obtain ⟨before,mid,val,w,inst,e,look⟩ := commit_lookup run bound entry
  rw [read] at look
  cases look
  have selected : ("eventSelected",q) ∈ n.node.effect.pre := by rw [pre];exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval (p := program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) w selected
  have held : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view mem] at e usedAt
  have ready : Scope (Source.view (snapshot s)).now := (active_scope init reach pos).current
  have certified := Issue.project (Issue.chosen ready pick usedAt) held e
  have edge := edge_iff.mpr ⟨n,norm,valid,run⟩
  have same := Invariant.write_locked (p := program)
    (Invariant.no_config_write _ _ "roster" (by decide)) edge
  have fixed : (Source.view (snapshot s)).now.lookup "roster" = t.now.lookup "roster" :=
    (visible_lookup shared_fields.1 _).trans same.symm
  intro item m cell count eq a k p
  obtain ⟨loc,kind⟩ := certified item m cell count eq a k p
  refine ⟨?_,kind⟩
  simp only [Place,Invariant.entityPlaces,Invariant.entities,Invariant.names,Invariant.items,fixed] at loc
  exact loc

end Rule.Ledger
