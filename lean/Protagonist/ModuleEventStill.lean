import Protagonist.ModuleEventSteady

/-! 自白批的完整效果和冻结前的选择属于同一整行。隔离选路不能发出
    揭示，因此同批也不可能借用隔离的移动列。 -/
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

open Delta.KeyImpact

variable {p : Actor} {part : V}

variable {gate : E} {dest : Exit} {j : Nat} {a seat : String} {result meta x : V}
  {board : Panel} {vs : List V} {tpe : Ty}

theorem alternatives (held : Stored Words snap.now)
    (pick : Event.Evidence.Pick expr)
    (selected : eval Round.program.library snap env expr = .ok out) :
    InPath Steady [.each,.right] out ∨ InPath (Said (fun _ => False) snap) [.each,.right] out := by
  rcases pick with offered | rfl
  · left
    rcases event_pick offered selected with rfl|⟨_,table,m⟩
    · rintro x ⟨_,_,_,eq,h⟩
      cases eq; contradiction
    change eval Round.program.library snap env (Casting.expr "G8.组合") = _ at table
    rw [Casting.expr,eval.eq_9,actual_table] at table
    obtain ⟨a,_,run⟩ := ok_bind table
    change eval eventLib snap [("_单位",a)] Event.table.body = _ at run
    unfold Event.table pureDef at run
    obtain ⟨_,_,source,seen,_⟩ := Agree.kept run m
    exact product_tagged (path := [.right]) (factors := strata)
      (fun _ r => by_groups held (.inl rfl) still_empty (still_accept _) r) source out seen
  · right
    rw [Event.isolationChoice,eval.eq_7] at selected
    obtain ⟨table,_,row⟩ := ok_bind selected
    change eval Round.program.library snap (("已选路径",table)::env)
      (collect "各自" Event.othersByActor Event.partT Event.Routes.item) = _ at row
    obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected row
    rintro part ⟨_,_,_,eq,hit⟩
    cases eq
    obtain ⟨_,_,_,item⟩ := back part hit
    exact isolated _ _ item

def FrozenAt (s t : State) (n : Normal) (env : Row) (mid : Snapshot) (vs : List V) :=
  (∃ before, writesAt Round.program n.node (snapshot s) env n.node.effect.pre = .ok before ∧
    install Round.program.schema n.node.point (snapshot s) before = .ok mid) ∧
  eval Round.program.library (Source.view mid) env chosenItems = .ok (.many .seq impactT vs) ∧
  t.now.lookup "eventBatch" = some (.many .seq impactT vs) ∧ ∀ v ∈ vs, Steady v

theorem Before.steady (h : Before root s t n l env gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (froze : Delta.KeyImpact.Frozen t p) : ∃ mid vs, FrozenAt s t n (env ++ n.env) mid vs := by
  have scope : Stored Words s.now := by
    rcases paired init dec h.prev with none|yes
    · obtain ⟨_,not,yes,_⟩ := h.confessed init none no_word froze
      exact False.elim (not yes)
    exact yes.1
  obtain ⟨j,hi,key⟩ := h.key
  obtain ⟨_,patch,choice,pre,pick⟩ := choice_data h.actual.mem key hi
  have write : ("eventBatch",chosenItems) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_cons_self ..
  obtain ⟨before,mid,val,w,inst,e,look⟩ := commit_lookup h.actual.run h.actual.bound write
  have save : ("eventSelected",choice) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval w save
  have seen : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view h.actual.mem] at e usedAt
  have tracks : Stored Words (Source.view (snapshot s)).now := by
    obtain ⟨_,look,valid⟩ := scope
    exact ⟨_,(visible_lookup tracks_granted _).trans look,valid⟩
  have full := (Invariant.reachable_layout init.1 (.extend h.prev h.actual.raw)).1
  obtain ⟨_,check,ty⟩ := full.1 "eventBatch" _ rfl
  change t.now.lookup "eventBatch" = _ at check
  rw [look] at check;cases check
  obtain ⟨ys,rfl,typed⟩ := typed_many ty
  rcases alternatives tracks pick usedAt with regular|iso
  · exact ⟨mid,ys,⟨_,w,inst⟩,e,look,fun _ m =>
      by_items regular (field_now seen) e _ ⟨_,_,_,rfl,m⟩⟩
  obtain ⟨x,mem,visible⟩ := froze
  rw [Invariant.items,look] at mem
  have what := unpack (typed x mem) visible
  obtain ⟨_,bad,_⟩ := by_items iso (field_now seen) e x ⟨_,_,_,rfl,mem⟩ p what
  exact False.elim bad

theorem FrozenAt.lookup (frozen : FrozenAt s t n (env ++ n.env) mid vs)
    (h : Before root s t n l env gate dest)
    (write : (k,expr) ∈ n.node.effect.patch)
    (actual : eval Round.program.library (Source.view mid) (env ++ n.env) expr = .ok out) :
    t.now.lookup k = some out := by
  obtain ⟨_,_,_,pre,put,read,lookup⟩ := commit_lookup h.actual.run h.actual.bound write
  obtain ⟨_,same,held⟩ := frozen.1
  cases Except.ok.inj (pre.symm.trans same)
  cases Except.ok.inj (put.symm.trans held)
  rw [Source.actual_view h.actual.mem] at read
  cases Except.ok.inj (actual.symm.trans read)
  exact lookup

end Joint.ModuleSupport.Origin.Track
