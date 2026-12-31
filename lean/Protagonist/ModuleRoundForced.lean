import Protagonist.ModuleRoundTable

/-! 真实遗言的首段只存在自动分支。为全部原始提交行排除隔离、任意席选择，并还原实际提交项。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Origin.Track
variable {title key actor note : String} {out : V}

open Rule.Source Rule.Agree
variable {silver : Bool}
variable {xs ys rows : List V} {eInput : E} {ty : Ty}

theorem initialItems (primed : Primed silver snap.now)
    (run : eval program.library snap env (Rule.Joint.first Event.impactT Event.all) = .ok out) :
    ∃ xs, out = (.many .seq Event.partT xs) ∧ xs ≠ [] ∧ ∀ x ∈ xs, component silver x := by
  rw [Rule.Joint.first,Casting.get,eval.eq_5,nth,eval.eq_5] at run
  obtain ⟨_,prefixRun,_⟩ := ok_bind run
  obtain ⟨_,used,_⟩ := ok_bind prefixRun
  obtain ⟨xs,rfl,ne,good⟩ := fixed_table primed used
  rw [used,E.n,eval.eq_1,E.empty,eval.eq_1] at run
  cases run
  exact ⟨_,rfl,ne,good⟩

theorem nobody (primed : Primed silver snap.now)
    (run : eval program.library snap env (no (empty Event.seatsHere)) = .ok (.b true)) : False := by
  have off := flip_exact (b := empty Event.seatsHere) (.inl rfl) run
  obtain ⟨_,_,xs,data,ne⟩ := Finale.Answers.empty_result off
  cases xs with
  | nil => exact Bool.false_ne_true (ne.mp rfl)
  | cons x xs =>
    rw [Event.seatsHere,Rule.Joint.audience] at data
    obtain ⟨_,_,_,_,test⟩ := Agree.kept data (x := x) ⟨_,_,_,rfl,.head _⟩
    obtain ⟨_,_,y,_,read,mem,cond⟩ := Rule.Progress.any_witness test
    obtain ⟨_,eq,_,valid⟩ := initialItems primed read
    cases eq
    obtain ⟨_,_,rfl⟩ := valid y mem
    obtain ⟨v,_,input,_,yes⟩ := Event.Bound.bin_result cond
    simp only [E.first,eval.eq_4,Casting.v,eval.eq_2] at input
    cases input
    cases yes

theorem common (primed : Primed silver snap.now)
    (run : eval program.library snap env Event.isolated = .ok (.b true)) : False := by
  obtain ⟨xs,stored,ne,valid⟩ := primed
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨key,ys,will,rfl⟩ := valid _ (.head _)
    have test := (checked_both run).1
    simp only [E.eq,eval.eq_5,E.first,eval.eq_4,Event.head,Casting.get,nth,
      Event.tracks,field_now stored,E.n,eval.eq_1,Event.noPlan,E.empty,E.pair,
      Event.missing,Casting.event,E.key] at test
    change (Except.ok (V.b (V.key "事件" key == .key "事件" "HSA.E4")) : Result V) =
      .ok (.b true) at test
    cases silver
    · rcases will with rfl|rfl <;> simp at test
    · change key = "MC.E11" at will
      simp [will] at test


variable {guard : E} {dest : Machine.Exit} {k : String}

theorem view_ready (primed : Primed silver s.now) : Primed silver (Rule.Source.view (snapshot s)).now := by
  obtain ⟨xs,saved,ok⟩ := primed
  exact ⟨_,(visible_lookup tracks_granted _).trans saved,ok⟩

theorem forced (leg : Transit s t l n env guard dest) (key : n.node.key = "七段")
    (primed : Primed silver s.now) : n.node = Rule.Progress.row "七段" 0 := by
  have choices : n.node ∈ Rule.Progress.rows "七段" := List.mem_filter.mpr ⟨leg.mem,beq_iff_eq.mpr key⟩
  change n.node ∈ [Rule.Progress.row "七段" 0, Rule.Progress.row "七段" 1,
    Rule.Progress.row "七段" 2] at choices
  have enabled := leg.active
  rcases List.mem_cons.mp choices with first|others
  · exact first
  rcases List.mem_cons.mp others with second|third
  · rw [second] at enabled
    change eval _ (Rule.Source.view (snapshot s)) []
      (both (no Event.isolated) (no (empty Event.seatsHere))) = _ at enabled
    exact False.elim (nobody (view_ready primed) (checked_both enabled).2)
  · rw [List.mem_singleton.mp third] at enabled
    exact False.elim (common (view_ready primed) enabled)

def Prepared (silver : Bool) (r : Row) := Batch (fixedColumn silver) r ∧ Invariant.items r "eventBatch" ≠ []

theorem selected_fixed (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (act : ActualStep s t n l ms)
    (leg : Transit s t l n env guard dest) (key : n.node.key = "七段")
    (primed : Primed silver s.now) (pc : t.pc = pcAt k) :
    k = "七提交" ∧ Prepared silver t.now := by
  have exactNode := forced leg key primed
  obtain ⟨_,mid,_,_,_,_,h⟩ := from_step init prev act.norm act.lab act.sent
  obtain ⟨_,read,saved⟩ := h.pre_read (k := "eventSelected")
    (x := Rule.Joint.first Event.impactT Event.all) (by rw [exactNode];decide +kernel)
  obtain ⟨xs,rfl,ne,valid⟩ := initialItems (view_ready primed) read
  obtain ⟨_,chosen,wrote⟩ := patch_at h act.ran (k := "eventBatch") (x := Event.chosenItems)
    (by rw [exactNode];exact List.mem_cons_self ..)
  have prior : (Rule.Source.view mid).now.lookup "eventSelected" = some (.many .seq Event.partT xs) :=
    (visible_lookup selected_granted _).trans saved
  change eval _ _ _ (Rule.Joint.payloads _ (f "eventSelected")) = _ at chosen
  rw [payloads_exact valid (field_now prior)] at chosen
  cases chosen
  refine ⟨?_,⟨_,wrote,?_⟩,?_⟩
  · have path := leg.entry
    rw [exactNode] at path
    have yes : target dest = .jump "七提交" := by
      have eq := List.mem_singleton.mp path
      exact congrArg (fun v => target v.2) eq
    exact Rule.Space.Cost.Target.jump.inj ((leg.jump pc).symm.trans yes)
  · intro x m
    obtain ⟨_,_,_,eq,inList⟩ := m
    cases eq
    obtain ⟨y,inside,rfl⟩ := List.mem_map.mp inList
    obtain ⟨_,h,rfl⟩ := valid _ inside
    exact h.1
  · simp [Invariant.items,wrote,ne]

end Joint.ModuleSupport.Delta.StartRound
