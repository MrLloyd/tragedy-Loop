import Protagonist.ModuleEventPaired

/-! 自白的每个真实取参都能沿同一轨读到一张合法制作实体。
    同时覆盖七事件日历与 AI 友好调用，并允许未触发或清空的整批。 -/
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

variable {w z : Row} {j : Nat} {xs : List V} {item : Item} {title note a : String}

theorem from_303 (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (run : execute Round.program s n l = .ok u)
    (mem : n.node ∈ Round.program.nodes)
    (key : n.node.key = "七调用") : Paired g u.now := by
  have rows : n.node ∈ atKey Round.program "七调用" :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr key⟩
  have whereAt : atKey Round.program "七调用" = [entryAt 4] := rfl
  rw [whereAt,List.mem_singleton] at rows
  have here : ("eventTracks",one (plan calledKey)) ∈ n.node.effect.patch := by
    rw [rows]; exact List.mem_iff_getElem?.mpr ⟨14,rfl⟩
  obtain ⟨env,_,bind,_⟩ := executed_event run
  obtain ⟨_,mid,_,writes,put,computed,read⟩ := commit_lookup run bind here
  rw [Source.actual_view mem] at computed
  have mode : (Source.view mid).now.lookup "m" = some (.key "模组" r.m) :=
    (visible_lookup (show grant Round.program.schema 310 .now "m" = some scopeT from rfl) _).trans
      (((install_frame put).2.2 _ (.inr (Invariant.no_config_write _ _ "m" (by decide) _))).trans
        (configured dec init reach (k:="m") (by decide)))
  obtain ⟨_,evalPlan,rfl⟩ := Bound.one_result computed
  obtain ⟨_,arg,_⟩ := Bound.call_result actual_links.2.2.2 evalPlan
  obtain ⟨id,rfl,inside⟩ := called mode arg
  by_cases speech : Confessor id
  case neg =>
    obtain ⟨_,rfl,inside⟩ := plan_result (show NoWord id from speech) arg evalPlan
    exact .inl ⟨_,read,_,rfl,fun _ mem => ⟨_,List.mem_singleton.mp mem,inside⟩⟩
  obtain ⟨vals,tested,_,saved⟩ := pre_saved (k:="eventActors")
    (x:=.cond (Event.crowd calledKey) noItems (Event.one (Casting.card "AI")))
    mem run bind writes put (by rw [rows];exact List.mem_cons_self ..) (by rw [rows]; decide)
  have entry : (Source.view (snapshot s)).now.lookup "m" = some (.key "模组" r.m) :=
    (visible_lookup (show grant Round.program.schema 310 .now "m" = some scopeT from rfl) _).trans
      (configured dec init reach (k:="m") (by decide))
  rw [eval.eq_6] at tested
  obtain ⟨_,test,tested⟩ := ok_bind tested
  obtain ⟨_,_,_,keyvalue,_⟩ := Bound.bin_result test
  obtain ⟨other,rfl,allowed⟩ := called entry keyvalue
  have impossible : ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains other = false := by
    have ok : ∀ x ∈ (directory "MZ" ++ directory "LL"),
        ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains x.2.1 = false := by decide +kernel
    rcases allowed with eq|yes
    · rw [eq];rfl
    obtain ⟨row,h,rfl⟩ := List.mem_map.mp yes
    rcases confessor_scope inside speech with ⟨m,_⟩|⟨m,_⟩ <;> rw [m] at h
    · exact ok _ (List.mem_append.mpr (.inl h))
    · exact ok _ (List.mem_append.mpr (.inr h))
  rw [Event.crowd,Event.test,in_list (show eval _ _ _ _ = .ok (.key "事件" other) from keyvalue),impossible] at test
  cases test
  change eval _ _ _ (Event.one (Casting.card "AI")) = .ok vals at tested
  rw [Event.one,E.one,eval.eq_4,Casting.card,E.key,eval.eq_1] at tested
  cases tested
  obtain ⟨_,rfl,inside⟩ := plan_result (show Words id from .inr speech) arg evalPlan
  refine .inr ⟨⟨_,read,_,rfl,fun _ m => ⟨_,List.mem_singleton.mp m,inside⟩⟩,
    [.key "卡" "AI"],saved,?_,?_⟩
  · rw [Width,Invariant.items,read];rfl
  intro x m
  exact ⟨"AI",List.mem_singleton.mp m,invoked dec init reach
    ((pc_key init.1 reach norm).trans (congrArg pcAt key))⟩

def linkedTracks (n : Node) :=
  (frame n "eventTracks" && frame n "eventActors") || preReset n "eventTracks" blankTracks ||
  ((n.key == "七事件" && n.point == 301) || n.key == "七调用") ||
  ((List.range stageCount).any fun i => n.key == Event.address "七段" i)

theorem linked : Round.program.nodes.all linkedTracks = true := by decide +kernel

theorem paired (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) : Paired g t.now := by
  induction reach with
  | initial =>
    have seed : root.now.lookup "eventTracks" = some blankTracks :=
      initial_field init.1 (by decide) (by decide +kernel) rfl
    exact .inl ⟨_,seed,_,rfl,fun _ h => by contradiction⟩
  | @extend s u l prev edge ih =>
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    have shape := List.all_eq_true.mp linked n.node mem
    simp only [linkedTracks,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      List.mem_range] at shape
    rcases shape with ((⟨one,two⟩|reset)|(⟨key,point⟩|key))|⟨j,hj,key⟩
    · have tracks := same_field exec one
      have actors := same_field exec two
      simpa only [Paired,Stored,Width,Invariant.items,tracks,actors] using ih
    · exact .inl ⟨_,Event.Evidence.cleared exec reset,_,rfl,fun _ m => by contradiction⟩
    · exact from_301 dec init prev norm exec mem key point
    · exact from_303 dec init prev norm exec mem key
    · exact paired_step ih exec mem key hj

end Joint.ModuleSupport.Origin.Track
