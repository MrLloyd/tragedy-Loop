import Protagonist.ModuleEventCosts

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

/-! 对 310 的减少列复用正式的来源审计。保护的实耗只可能由 311 加入。 -/
open Rule.Space Rule.Event.Evidence
def removePath : List Way := [.right,.left,.each,.left,.right]
def removeTrack : List Way := .each :: .right :: removePath

def removalLeaf (e : E) (ds : List Way) :=
  ds.isEmpty && (sameE e (token "密") || sameE e (token "友"))
def OrdinaryCost (x : V) := x = V.key "种类" "密" ∨ x = V.key "种类" "友"

theorem remove_plain {e : E} {ds : List Way} (tag : Rule.Source.inspect removalLeaf e ds = true)
    (read : eval lib snap env e = .ok out) : InPath OrdinaryCost ds out := by
  apply inspect_ok (valid := fun _ => True) _ _ tag trivial read
  · intros;trivial
  · intro env _ e path good val run
    simp only [removalLeaf,Bool.and_eq_true,List.isEmpty_iff,Bool.or_eq_true] at good
    rw [good.1]
    rcases good.2 with h|h <;> rw [sameE_eq h,token,E.key,eval.eq_1] at run <;> cases run
    · exact .inl rfl
    · exact .inr rfl

def checkColumn (d : Formula) :=
  match d.body with
  | .bind _ raw _ => Rule.Source.inspect removalLeaf raw removeTrack
  | _ => false

theorem cost_checked : Rule.Source.scope.all checkColumn = true := by decide +kernel

theorem ordinary_costs (P : String → Prop) (snap : Snapshot) : Accepted P snap (InPath OrdinaryCost removePath) := by
  intro recipe mem k _ _ f atSlot tail body i _ _ defn result run
  have ok := List.all_eq_true.mp cost_checked f (List.mem_flatMap.mpr ⟨recipe,mem,atSlot⟩)
  rw [checkColumn,defn] at ok
  exact remove_plain (ds:=removeTrack) ok run

def OrdinaryRows := InPath OrdinaryCost [.each,.left,.right]
theorem remove_project {xs : V}
    (good : InPath (InPath OrdinaryCost removePath) [.each,.right] xs)
    (held : snap.now.lookup "eventSelected" = some xs)
    (run : eval lib snap env (Event.projectAll Event.chosenItems 1 countT) = .ok out) :
    OrdinaryRows out := by
  intro x m
  obtain ⟨_,_,_,rows,parts,inside,proj,hm⟩ := Ledger.from_each (i := "并项") (a := "累计.并项")
    (t:=countT) (by decide) run m
  have items := by_items good (field_now held) parts
  have result : OrdinaryRows rows := by
    change eval _ _ _ (v "并项").second.first = _ at proj
    refine unleft ?_ proj
    intro _ used
    refine unright ?_ used
    intro _ e
    rw [v,eval.eq_2] at e
    cases e
    exact items _ inside
  exact result x hm

theorem no_remove_guard {xs : List Ledger.Count}
    (costs : OrdinaryRows (Ledger.cells xs)) : Ledger.noGuards xs := by
  intro z
  apply Ledger.absent
  intro member
  obtain ⟨⟨_,w⟩,m,eq⟩ := List.mem_map.mp member
  simp only at eq
  subst_vars
  have ok : OrdinaryCost (.key "种类" "护") :=
    costs _ ⟨_,_,_,rfl,List.mem_map_of_mem (f:=Ledger.row) m⟩ _ _ rfl _ _ rfl
  exact (by simp [OrdinaryCost] : ¬ OrdinaryCost (.key "种类" "护")) ok

theorem Before.no_other_cost (h : Before root s t n l env gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    {adds removes : List Ledger.Count}
    (ap : t.now.lookup "adds" = some (Ledger.cells adds))
    (rm : t.now.lookup "removes" = some (Ledger.cells removes)) :
    Ledger.noGuards adds ∧ Ledger.noGuards removes := by
  obtain ⟨i,hi,key⟩ := h.key
  obtain ⟨_,patch,term,pre,pick⟩ := choice_data h.actual.mem key hi
  have write : ("removes",Event.projectAll Event.chosenItems 1 countT) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨7,rfl⟩
  have add : ("adds",Event.projectAll Event.chosenItems 0 countT) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨6,rfl⟩
  obtain ⟨before,mid,val,w,inst,e,look⟩ := commit_lookup h.actual.run h.actual.bound write
  obtain ⟨_,_,_,w',inst',e',look'⟩ := commit_lookup h.actual.run h.actual.bound add
  rw [w] at w';cases w'
  rw [inst] at inst';cases inst'
  rw [rm] at look;cases look
  rw [ap] at look';cases look'
  have save : ("eventSelected",term) ∈ n.node.effect.pre := by rw [pre];exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) w save
  have seen : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view h.actual.mem] at e e' usedAt
  constructor
  · have ready : Ledger.Scope (Source.view (snapshot s)).now :=
      (Ledger.active_scope init.1 h.prev (Position.reachable_position init.1 h.prev)).current
    have ok := Ledger.Issue.project (Ledger.Issue.chosen ready pick usedAt) seen e'
    intro z
    apply Ledger.absent
    intro pos
    obtain ⟨x,m,eq⟩ := List.mem_map.mp pos
    exact (Ledger.certified_row ok x m).2 (congrArg Prod.snd eq)
  · obtain ⟨_,read,good⟩ := tracks_at init dec h.prev
    have tracks : Stored (Local r.m) (Source.view (snapshot s)).now :=
      ⟨_,(visible_lookup tracks_granted _).trans read,good⟩
    have empty : EmptyOK (InPath OrdinaryCost removePath) := by
      intro lib snap env out read
      exact remove_plain (ds:=removeTrack) (by decide +kernel) read
    have iso : IsolationOK (Source.view (snapshot s)) (InPath OrdinaryCost removePath) := by
      intro env out read
      exact remove_plain (ds:=.right::removePath) (by decide +kernel) read
    exact no_remove_guard (remove_project
      (by_choice tracks (.inl rfl) empty (ordinary_costs _ _) iso pick usedAt) seen e)

end Joint.ModuleSupport.Origin.Track
