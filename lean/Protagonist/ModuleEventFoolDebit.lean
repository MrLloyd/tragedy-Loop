import Protagonist.ModuleEventBatchPoint
import Protagonist.ModuleEventSettled

/-! 310 只提交密和友的扣项，311 另加护卫实耗。两者都不扣不安。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

open Delta Rule.Death Rule.Event.Evidence Rule.Space
variable {j : Lean.Json} {p p' : Panel} {e : Section} {row : Read} {v : Joint.View}
  {note key actor : String}

theorem Before.ordinary_rows (h : Before root s t n l env gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    {removes : List Ledger.Count} (rm : t.now.lookup "removes" = some (Ledger.cells removes)) :
    OrdinaryRows (Ledger.cells removes) := by
  obtain ⟨i,hi,key⟩ := h.key
  obtain ⟨_,patch,term,pre,pick⟩ := choice_data h.actual.mem key hi
  have write : ("removes",Event.projectAll Event.chosenItems 1 countT) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨7,rfl⟩
  obtain ⟨_,mid,_,w,inst,e,look⟩ := commit_lookup h.actual.run h.actual.bound write
  rw [rm] at look;cases look
  have save : ("eventSelected",term) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) w save
  have seen : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view h.actual.mem] at e usedAt
  obtain ⟨_,read,good⟩ := tracks_at init dec h.prev
  have tracks : Stored (Local r.m) (Source.view (snapshot s)).now :=
    ⟨_,(visible_lookup tracks_granted _).trans read,good⟩
  have empty : EmptyOK (InPath OrdinaryCost removePath) := by
    intro lib snap env out read
    exact remove_plain (ds:=removeTrack) (by decide +kernel) read
  have iso : IsolationOK (Source.view (snapshot s)) (InPath OrdinaryCost removePath) := by
    intro env out read
    exact remove_plain (ds:=.right::removePath) (by decide +kernel) read
  exact remove_project (by_choice tracks (.inl rfl) empty (ordinary_costs _ _) iso pick usedAt) seen e

theorem no_panic_cost {xs : List Ledger.Count} {gs : List String}
    (costs : OrdinaryRows (Ledger.cells xs)) :
    Ledger.measure (k,"不安") (xs ++ charges gs) = 0 := by
  apply Ledger.absent
  intro pos
  obtain ⟨⟨_,amount⟩,m,eq⟩ := List.mem_map.mp pos
  simp only at eq
  subst_vars
  rcases List.mem_append.mp m with old|paid
  · have ok : OrdinaryCost (.key "种类" "不安") :=
      costs _ ⟨_,_,_,rfl,List.mem_map_of_mem (f:=Ledger.row) old⟩ _ _ rfl _ _ rfl
    exact (by simp [OrdinaryCost] : ¬ OrdinaryCost (.key "种类" "不安")) ok
  · simp [charges] at paid

theorem no_debit311 (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (reach : Reach Round.program root t) (act : ActualStep t u n l ms)
    (pt : n.node.point = 311) (pre : Supplies t.now p) (afterP : Supplies u.now p')
    (nonboard : k ∉ boardNames) : p.count k "不安" ≤ p'.count k "不安" := by
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 reach
  obtain ⟨_,_,_,_,_,_,before⟩ := previous init.1 reach tr.pc tr.mem pt
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨_,_,_,_,safe,_,_,ok,stored,run⟩ := submitted dec init seat before h pt
  have all := ok
  obtain ⟨ds,gs,hero,rfl,each⟩ := ok
  have member := (before.board dec init seat).sites.listed dec init before.prev
  obtain ⟨xs,rfl,names⟩ := spenders safe (fun x m => listed dec init (member.active m))
    all (typed_costs init before h stored)
  have checked := List.all_eq_true.mp cost_nodes _ h.node
  simp only [costNode,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at checked
  obtain ⟨_,_,_,pool,_,_,m⟩ :=
    charges_read h (Invariant.reachable_layout init.1 reach).1 pt (paid_rows names run)
  rw [stock_flow h act.ran (containsWrite_mem checked.2) checked.1.1.2 pool pre afterP _ _ nonboard]
  rw [no_panic_cost (before.ordinary_rows dec init m),Nat.sub_zero]
  exact Nat.le_add_right _ _

end Joint.ModuleSupport.Origin.Track
