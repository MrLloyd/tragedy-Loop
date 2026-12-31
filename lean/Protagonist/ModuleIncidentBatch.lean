import Protagonist.ModuleIncidentFields
import Protagonist.ModuleEventProductSize

/-! 用当前轨第一格排除隔离选择。保留积中整行、真实来源、冻结表、宽度以及其余字段的同次求值。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Event Rule.Agree Rule.Source
variable {P : String → Prop} {φ : V → Prop} {gate : E} {dest : Machine.Exit}
  {expr : E} {vs : List V} {out : V}

theorem unisolated (held : Track.Stored P snap.now) (absent : P "") (outside : ¬P "HSA.E4")
    (chosen : eval lib snap env Event.isolated = .ok (.b true)) : False := by
  obtain ⟨_,saved,ys,rfl,cells⟩ := held
  have read : eval lib snap env Event.tracks = .ok (.many .seq planT ys) := field_now saved
  have none : eval lib snap env noPlan = .ok (planV []) := by rw [noPlan,E.empty,eval.eq_1];rfl
  have zero : eval lib snap env (.n 0) = .ok (.n 0) := by rw [E.n,eval.eq_1];rfl
  have one : eval lib snap env (Event.head Event.tracks noPlan) = .ok (ys[0]?.getD (planV [])) :=
    index_exact read zero none
  have valid : Track.OnCell P (ys[0]?.getD (planV [])) := by
    cases eq : ys[0]? with
    | none => exact ⟨[],rfl,fun _ h => by contradiction⟩
    | some y => exact cells y (List.mem_of_getElem? eq)
  obtain ⟨xs,eq,stored⟩ := valid
  rw [eq] at one
  have first : eval lib snap env (Event.head (Event.head Event.tracks noPlan) (missing.pair (.n 0))) =
      .ok (stageV (xs.headD ("",0))) := by
    have blank : eval lib snap env (missing.pair (.n 0)) = .ok (stageV ("",0)) := by
      simp only [E.n,E.pair,missing,Casting.event,E.key,eval];rfl
    have test := index_exact (xs:=xs.map stageV) (t:=stageT) one zero blank
    cases xs <;> exact test
  have allowed : P (xs.headD ("",0)).1 := by
    cases xs
    · exact absent
    exact stored _ List.mem_cons_self
  rcases or_cond chosen with ⟨hit,_⟩|⟨_,bad⟩
  · rw [E.eq,eval.eq_5,E.first,eval.eq_4,first,Casting.event,E.key,eval.eq_1] at hit
    change Except.ok (V.b (codeV (xs.headD ("",0)).1 == codeV "HSA.E4")) = _ at hit
    exact outside ((V.key.inj (beq_iff_eq.mp (V.b.inj (Except.ok.inj hit)))).2 ▸ allowed)
  rw [E.b,eval.eq_1] at bad;cases bad

theorem common (h : Track.Before root s t n l env gate dest) (held : Track.Stored P s.now)
    (absent : P "") (outside : ¬P "HSA.E4") :
    n.node.effect.patch = Event.prep ∧ ∃ choice, n.node.effect.pre = Event.saved choice ∧
      (choice = Rule.Joint.first Event.impactT Event.all ∨ choice = Event.selectedItems) := by
  obtain ⟨j,hi,key⟩ := h.key
  have rows : n.node ∈ atKey program (Event.address "七段" j) :=
    List.mem_filter.mpr ⟨h.actual.mem,beq_iff_eq.mpr key⟩
  rw [stage_rows j hi] at rows
  have shape : choosing j = [chosenAt j 0,chosenAt j 1,chosenAt j 2] := rfl
  rw [shape] at rows
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
  rcases rows with eq|eq|eq
  · rw [eq]; exact ⟨rfl,_,rfl,.inl rfl⟩
  · rw [eq]; exact ⟨rfl,_,rfl,.inr rfl⟩
  have seen := h.actual.active
  rw [Progress.view,Source.actual_view h.actual.mem,eq] at seen
  obtain ⟨_,read,good⟩ := held
  have valid : Track.Stored P (Source.view (snapshot s)).now :=
    ⟨_,(visible_lookup tracks_granted _).trans read,good⟩
  exact False.elim (unisolated valid absent outside seen)

theorem regular (held : Track.Stored P snap.now) (absent : P "")
    (empty : Track.EmptyOK φ) (accepted : Track.Accepted P snap φ) 
    (offered : expr = Rule.Joint.first Event.impactT Event.all ∨ expr = Event.selectedItems)
    (selected : eval Round.program.library snap env expr = .ok out) :
    InPath φ [.each,.right] out := by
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
      (fun _ r => Track.by_groups held absent empty accepted r) source out seen

structure Batched (s t : State) (n : Normal) (env : Row) (mid : Snapshot) (vs : List V) : Prop where
  kept : ∃ before, writesAt program n.node (snapshot s) env n.node.effect.pre = .ok before ∧
    install program.schema n.node.point (snapshot s) before = .ok mid
  selected : eval program.library (Source.view mid) env Event.chosenItems = .ok (.many .seq Event.impactT vs)
  saved : t.now.lookup "eventBatch" = some (.many .seq Event.impactT vs)
  width : vs.length ≤ Track.Width s.now

theorem batch (h : Track.Before root s t n l env gate dest) (init : Start q (d.json z g) root)
    (held : Track.Stored P s.now) (absent : P "") (outside : ¬P "HSA.E4")
    (empty : Track.EmptyOK φ) (accept : Track.Accepted P (Source.view (snapshot s)) φ) :
    ∃ mid vs, Batched s t n (env ++ n.env) mid vs ∧ ∀ x ∈ vs, φ x := by
  obtain ⟨patch,choice,pre,pick⟩ := common h held absent outside
  have write : ("eventBatch",chosenItems) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_cons_self ..
  obtain ⟨_,mid,val,w,inst,e,look⟩ := commit_lookup h.actual.run h.actual.bound write
  have save : ("eventSelected",choice) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval w save
  have seen : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view h.actual.mem] at e usedAt
  have tracks : Track.Stored P (Source.view (snapshot s)).now := by
    obtain ⟨_,look,valid⟩ := held
    exact ⟨_,(visible_lookup tracks_granted _).trans look,valid⟩
  have full := (Invariant.reachable_layout init.1 (.extend h.prev h.actual.raw)).1
  obtain ⟨_,check,ty⟩ := full.1 "eventBatch" _ rfl
  change t.now.lookup "eventBatch" = _ at check
  rw [look] at check;cases check
  obtain ⟨ys,rfl,typed⟩ := typed_many ty
  refine ⟨mid,ys,⟨⟨_,w,inst⟩,e,look,?_⟩,fun _ m =>
    Track.by_items (regular tracks absent empty accept pick usedAt) (field_now seen) e _ ⟨_,_,_,rfl,m⟩⟩
  have eq : Track.Width (Source.view (snapshot s)).now = Track.Width s.now := by
    rw [Track.Width,Invariant.items,Source.view,restrict,visible_lookup tracks_granted];rfl
  rcases Track.table_size tracks pick usedAt with sz|sz
  · obtain ⟨_,_,eq,len⟩ := Track.payload_size sz (field_now seen) e
    cases eq;rw [len]; exact Nat.zero_le _
  obtain ⟨_,_,same,len⟩ := Track.payload_size sz (field_now seen) e
  cases same;rw [len,eq];exact Nat.le_refl _

theorem Batched.lookup {k} (frozen : Batched s t n (env ++ n.env) mid vs)
    (h : Track.Before root s t n l env gate dest)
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

end Joint.ModuleSupport.Origin.Incident
