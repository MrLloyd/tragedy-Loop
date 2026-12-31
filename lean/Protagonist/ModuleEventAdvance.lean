import Protagonist.ModuleEventTracks

/-! 逐槽使用当前行的原当事序、冻结选择与调用键。推进只依赖控制点
    实际计算出的序列，未用效果的公开标题或推断出的邻接关系。 -/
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

def chosen := Event.col 15 (atIndex (v "各项") Event.slot (Impact.data {}))
def move := E.call advanceOne.key (track.pair chosen)

theorem next (closed : Closed P) (frozen : Stored P snap.now)
    (ok : eval Round.program.library snap env Event.queue = .ok out) : OnRows P out := by
  obtain ⟨_,saved,ys,rfl,cells⟩ := frozen
  have get (lib : Library) (env : Row) : eval lib snap env tracks = .ok (.many .seq planT ys) :=
    field_now saved
  obtain ⟨entry,unit,_⟩ := Event.Evidence.actual_links
  obtain ⟨selected,_,success⟩ := Bound.call_result entry ok
  let args := [("各项",selected)]
  have count : eval eventBody snap args tracks.size = .ok (.n ys.length) :=
    Death.eval_at_un .len (get eventBody args)
  have ix : eval eventBody snap args tracksIndex =
      .ok (.many .seq .nat ((List.range ys.length).map V.n)) := Death.eval_at_un .range count
  change eval eventBody snap args (collect "当事序" tracksIndex planT move) = _ at success
  refine Bound.collected (by decide : "当事序" ≠ "累计." ++ "当事序") (OnCell P) ix ?_ success
  intro key hk pre val h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  let row := [("当事序",V.n i),("累计.当事序",V.many .seq planT pre),("各项",selected)]
  have small := List.mem_range.mp hi
  have num : eval eventBody snap row Event.slot = .ok (.n i) := by rw [Event.slot,Casting.v,eval];rfl
  have none : eval eventBody snap row noPlan = .ok (planV []) := by rw [noPlan,E.empty,eval];rfl
  have at_i : eval eventBody snap row track = .ok ys[i] := by
    rw [track,index_exact (get _ _) num none]
    simp [List.getElem?_eq_getElem small]
  obtain ⟨xs,hit,old⟩ := cells _ (List.getElem_mem small)
  rw [hit] at at_i
  obtain ⟨_,pair,result⟩ := Bound.call_result unit h
  obtain ⟨_,tag,first,_,build⟩ := Bound.bin_result pair
  cases Except.ok.inj (at_i.symm.trans first)
  cases build
  exact single_step old closed result

theorem advance (closed : Closed P) (oldScope : Stored P s.now)
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = Event.address "七段" i) (hi : i < stageCount) :
    Stored P u.now := by
  obtain ⟨pt,patch,q,pre,_⟩ := choice_data member key hi
  obtain ⟨env,_,bind,_⟩ := executed_event exec
  have hw : ("eventTracks",Event.queue) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  obtain ⟨_,mid,_,write,installed,computed,read⟩ := commit_lookup exec bind hw
  refine ⟨_,read,next closed ?_ computed⟩
  obtain ⟨xs,saved,bound⟩ := oldScope
  refine ⟨_,?_,bound⟩
  rw [pt,restrict,visible_lookup tracks_granted]
  refine ((install_frame installed).2.2 "eventTracks" (.inl ?_)).trans saved
  rw [writes_names (p := Round.program) (n := n.node) (s := snapshot s) (env := env ++ n.env) write,pre]
  simp [Event.saved]

theorem plan_result {src : E} (allowed : P k)
    (arg : eval Round.program.library snap env src = .ok (.key "事件" k))
    (on : eval Round.program.library snap env (plan src) = .ok out) : OnCell P out := by
  obtain ⟨_,read,body⟩ := Bound.call_result actual_links.2.2.2 on
  cases Except.ok.inj (arg.symm.trans read)
  exact ⟨_,Except.ok.inj (body.symm.trans (plans_exact _ _ k)),on_query allowed⟩

theorem direct (cat : P "") (allowed : P k)
    (arg : eval Round.program.library snap env Event.actual = .ok (.key "事件" k))
    (run : eval Round.program.library snap env directPlan = .ok out) : OnCell P out := by
  rw [directPlan] at run
  rcases Bound.cond_result run with black | rest
  · simp only [one,E.one,E.pair,missing,event,E.key,E.n,eval] at black
    cases black
    exact ⟨[("",0)],rfl,fun x m => by cases List.mem_singleton.mp m;exact cat⟩
  rcases Bound.cond_result rest with twice | row
  · obtain ⟨_,_,left,right,same⟩ := Bound.bin_result twice
    obtain ⟨xs,rfl,hx⟩ := plan_result allowed arg left
    obtain ⟨ys,rfl,hy⟩ := plan_result allowed arg right
    cases same
    exact ⟨xs ++ ys,by simp only [planV,List.map_append]; rfl,
      fun x m => (List.mem_append.mp m).elim (hx x) (hy x)⟩
  · exact plan_result allowed arg row

theorem repeated (cat : P "") (allowed : P k)
    (arg : eval Round.program.library snap env Event.actual = .ok (.key "事件" k))
    (run : eval Round.program.library snap env (repeatFor directPlan) = .ok out) : OnRows P out := by
  rcases Bound.cond_result run with board|cards
  · obtain ⟨_,h,rfl⟩ := Bound.one_result board
    obtain ⟨xs,rfl,b⟩ := direct cat allowed arg h
    exact ⟨_,rfl,fun v m => ⟨_,List.mem_singleton.mp m,b⟩⟩
  · obtain ⟨n,_,_,h,result⟩ := Bound.bin_result cards
    obtain ⟨xs,rfl,b⟩ := direct cat allowed arg h
    cases n <;> try contradiction
    cases result
    exact ⟨_,rfl,fun v m => ⟨_,(List.mem_replicate.mp m).2,b⟩⟩

end Joint.ModuleSupport.Origin.Track
