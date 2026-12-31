import Protagonist.ModuleEventNative

/-! 对任意可达前缀，eventTracks 每个未消费段仅能出自本模组，
    包括 303 和两个特殊事件插段。黑猫的空键不产生角色或事件证据。 -/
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

theorem opening (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (start : (n.node.key = "七事件" ∧ n.node.point = 301) ∨ n.node.key = "七调用") :
    Stored (Local r.m) u.now := by
  obtain ⟨env,_,bind,_⟩ := executed_event exec
  have fixed (k : String) (mem : k ∈ Casting.layout.map Prod.fst) : allow Round.program.schema n.node.point k = none :=
    Invariant.no_config_write _ _ k mem n.node.point
  rcases start with ⟨k,point⟩|k
  · have rows : n.node ∈ atKey Round.program "七事件" :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr k⟩
    rw [entry_rows] at rows
    have patch : n.node.effect.patch = onOccurrence := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
      rcases rows with eq|eq|eq
      · rw [eq] at point; contradiction
      all_goals rw [eq]; rfl
    have here : ("eventTracks",repeatFor directPlan) ∈ n.node.effect.patch := by
      rw [patch]; exact List.mem_iff_getElem?.mpr ⟨17,rfl⟩
    obtain ⟨_,mid,_,writes,put,computed,read⟩ := commit_lookup exec bind here
    have day : mid.now.lookup "day" = s.now.lookup "day" := by
      refine (install_frame put).2.2 _ (.inl ?_)
      rw [writes_names writes]
      simpa [Source.prior] using (at_301 member point).1
    obtain ⟨_,allowed,key⟩ := actual init dec reach norm point day
      ((install_frame put).2.2 _ (.inr (fixed "calendar" (by decide)))) (env ++ n.env)
    rw [Source.actual_view member] at computed
    exact ⟨_,read,repeated (.inl rfl) allowed key computed⟩
  · have rows : n.node ∈ atKey Round.program "七调用" :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr k⟩
    have whereAt : atKey Round.program "七调用" = [entryAt 4] := rfl
    rw [whereAt,List.mem_singleton] at rows
    have here : ("eventTracks",one (plan calledKey)) ∈ n.node.effect.patch := by
      rw [rows]; exact List.mem_iff_getElem?.mpr ⟨14,rfl⟩
    obtain ⟨_,mid,_,_,put,computed,read⟩ := commit_lookup exec bind here
    rw [Source.actual_view member] at computed
    have mode : (Source.view mid).now.lookup "m" = some (.key "模组" r.m) :=
      (visible_lookup (show grant Round.program.schema 310 .now "m" = some scopeT from rfl) _).trans
        (((install_frame put).2.2 _ (.inr (fixed "m" (by decide)))).trans
          (configured dec init reach (k:="m") (by decide)))
    obtain ⟨_,run,rfl⟩ := Bound.one_result computed
    obtain ⟨_,arg,_⟩ := Bound.call_result actual_links.2.2.2 run
    obtain ⟨key,rfl,allowed⟩ := called mode arg
    obtain ⟨_,rfl,inside⟩ := plan_result allowed arg run
    exact ⟨_,read,_,rfl,fun _ mem => ⟨_,List.mem_singleton.mp mem,inside⟩⟩

theorem tracks_at (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) : Stored (Local r.m) t.now := by
  induction reach with
  | initial =>
    have seed : root.now.lookup "eventTracks" = some blankTracks :=
      initial_field init.1 (by decide) (by decide +kernel) rfl
    exact ⟨_,seed,_,rfl,fun _ m => by contradiction⟩
  | @extend s u l prev edge ih =>
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    have shape := List.all_eq_true.mp track_shapes n.node mem
    simp only [trackShape,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      List.mem_range] at shape
    rcases shape with ((fix|reset)|start)|⟨i,hi,key⟩
    · obtain ⟨v,held,good⟩ := ih
      exact ⟨_,(same_field exec fix).trans held,good⟩
    · exact ⟨_,cleared exec reset,_,rfl,fun _ m => by contradiction⟩
    · exact opening init dec prev norm exec mem start
    · exact advance (calls_local _) ih exec mem key hi

theorem belongs (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) :
    ∀ track ∈ Invariant.items t.now "eventTracks", ∀ ss, track = V.many .seq stageT ss →
      ∀ key ordinal, V.pair (.key "事件" key) (.n ordinal) ∈ ss → Local r.m key := by
  obtain ⟨_,look,ys,rfl,inside⟩ := tracks_at init dec reach
  intro v mem ss eq key ordinal used
  rw [Invariant.items,look] at mem
  obtain ⟨xs,rfl,ok⟩ := inside _ mem
  cases eq
  obtain ⟨x,m,same⟩ := List.mem_map.mp used
  exact (V.key.inj (V.pair.inj same).1).2 ▸ ok x m

end Joint.ModuleSupport.Origin.Track
