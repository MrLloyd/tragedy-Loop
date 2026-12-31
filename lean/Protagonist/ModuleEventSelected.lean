import Protagonist.ModuleEventComponent

/-! 每个有效选择先由该槽在冻结前的段轨求值。笛卡尔积、去冲突和
    正式选路只从这些分量取项，隔离选择另用其真实表达验证。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

theorem by_groups (held : Stored P snap.now) (absent : P "")
    (empty : EmptyOK φ) (accepted : Accepted P snap φ)
    (run : eval eventLib snap env strata = .ok out) :
    InPath φ [.each,.each,.right] out := by
  obtain ⟨_,_,_,src,rfl,back⟩ := Event.Routes.each_collected run
  have duplicate := held
  obtain ⟨_,saved,ys,rfl,_⟩ := duplicate
  have domain : eval eventLib snap env Event.tracksIndex =
      .ok (.many .seq .nat ((List.range ys.length).map V.n)) :=
    Death.eval_at_un .range (show eval eventLib snap env Event.tracks.size = .ok (.n ys.length)
      from Death.eval_at_un .len (Deal.Evidence.field_now saved))
  cases Except.ok.inj (domain.symm.trans src)
  rintro y ⟨_,_,_,e,m⟩
  cases e
  obtain ⟨idx,hidx,_,call⟩ := back y m
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hidx
  obtain ⟨_,num,step⟩ := Event.Bound.call_result stage_link call
  rw [v,eval.eq_2] at num
  cases num
  exact by_stage held absent empty accepted (i := i) (by rw [Invariant.items,saved];exact List.mem_range.mp inside) step

def IsolationOK (snap : Snapshot) (φ : V → Prop) :=
  ∀ ⦃env out⦄, eval Round.program.library snap env Event.Routes.item = .ok out →
    InPath φ [.right] out

theorem by_choice (held : Stored P snap.now) (absent : P "")
    (empty : EmptyOK φ) (accepted : Accepted P snap φ) (iso : IsolationOK snap φ)
    (pick : Event.Evidence.Pick expr)
    (selected : eval Round.program.library snap env expr = .ok out) :
    InPath φ [.each,.right] out := by
  rcases pick with offered | rfl
  · rcases event_pick offered selected with rfl|⟨_,table,m⟩
    · rintro x ⟨_,_,_,eq,h⟩
      cases eq; contradiction
    change eval Round.program.library snap env (Casting.expr "G8.组合") = _ at table
    rw [Casting.expr,eval.eq_9,actual_table] at table
    obtain ⟨a,_,run⟩ := ok_bind table
    change eval eventLib snap [("_单位",a)] Event.table.body = _ at run
    unfold Event.table pureDef at run
    obtain ⟨_,_,source,seen,_⟩ := Agree.kept run m
    exact product_tagged (path := [.right]) (factors := strata)
      (fun _ r => by_groups held absent empty accepted r) source out seen
  · rw [Event.isolationChoice,eval.eq_7] at selected
    obtain ⟨table,_,row⟩ := ok_bind selected
    change eval Round.program.library snap (("已选路径",table)::env)
      (collect "各自" Event.othersByActor Event.partT Event.Routes.item) = _ at row
    obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected row
    rintro part ⟨_,_,_,eq,hit⟩
    cases eq
    obtain ⟨_,_,_,item⟩ := back part hit
    exact iso item

theorem by_items {src : E} {xs : V} (good : InPath φ [.each,.right] xs)
    (held : eval lib snap env src = .ok xs)
    (run : eval lib snap env (Rule.Joint.payloads Event.impactT src) = .ok out) :
    InPath φ [.each] out := by
  obtain ⟨_,_,_,e,rfl,back⟩ := Event.Routes.each_collected run
  cases Except.ok.inj (held.symm.trans e)
  rintro x ⟨_,_,_,eq,m⟩
  cases eq
  obtain ⟨part,h,_,p⟩ := back x m
  have key := good part ⟨_,_,_,rfl,h⟩
  rw [E.second,eval.eq_4,v,eval.eq_2] at p
  change Unary.apply .snd part = _ at p
  cases part <;> try contradiction
  cases p
  exact key _ _ rfl

def Batch (φ : V → Prop) (r : Row) :=
  ∃ x, r.lookup "eventBatch" = some x ∧ InPath φ [.each] x

theorem selected (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = Event.address "七段" i) (hi : i < Event.stageCount)
    (held : Stored P s.now) (absent : P "")
    (empty : EmptyOK φ) (accepted : Accepted P (Source.view (snapshot s)) φ)
    (iso : IsolationOK (Source.view (snapshot s)) φ) : Batch φ u.now := by
  obtain ⟨pt,patch,q,pre,pick⟩ := choice_data member key hi
  have write : ("eventBatch",Event.chosenItems) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_cons_self ..
  obtain ⟨env,_,_,bound,_⟩ := taken_exit exec
  obtain ⟨before,mid,val,w,inst,e,look⟩ := commit_lookup exec bound write
  have save : ("eventSelected",q) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) w save
  have seen : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view member] at e usedAt
  have tracks : Stored P (Source.view (snapshot s)).now := by
    obtain ⟨_,look,valid⟩ := held
    exact ⟨_,(visible_lookup tracks_granted _).trans look,valid⟩
  exact ⟨_,look,by_items (by_choice tracks absent empty accepted iso pick usedAt) (field_now seen) e⟩

end Joint.ModuleSupport.Origin.Track
