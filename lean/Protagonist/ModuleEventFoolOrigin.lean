import Protagonist.ModuleEventFoolDebit
import Protagonist.ModuleEventOriginTable
import Protagonist.ModuleIncidentDeaths
import Protagonist.ModulePlacedKeyFace

/-! 反查 312 的所有来源行。若制作属于 MC，死亡批留下的任一当前面均不是魔术师。 -/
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

theorem not_wizard (mc : r.m = "MC") (cast : Cast r g d)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) :
    deathFace r g d p k ≠ "魔术师" := by
  let c := exactScope r g d
  let base := slot g d k
  have ok : Native r.m (c.face k base) := by
    rw [Scope.face]
    split
    · exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩
    · exact initial_native c (cast.native loaded k) k
  have no : "魔术师" ∉ nativeRoles r.m := by rw [mc];decide +kernel
  have bad : (c.face k base).front ≠ "魔术师" := fun eq => no (eq ▸ ok.1)
  change c.current p k base ≠ _
  intro eq
  rw [Scope.current] at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rw [Scope.dealt] at eq
  split at eq <;> try contradiction
  split at eq
  · cases face : (c.face k base).back with
    | none => rw [face] at eq;exact bad eq
    | some x =>
      rw [face] at eq
      change x = "魔术师" at eq
      subst x
      exact no (ok.2 _ face).1
  · exact bad eq

theorem group_stable : Round.program.nodes.all fun n =>
    !Incident.group.contains n.key || stableField n "deathOrigins" := by decide +kernel

theorem trigger_rows (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt k) (here : k ∈ Incident.group) :
    ∃ p xs, t.now.lookup "deathOrigins" = some (OriginRows r g d p xs) := by
  induction reach generalizing k with
  | initial =>
    have eq := same_pc ((Finale.initial_control init.1).2.symm.trans pc)
    exact False.elim ((by decide +kernel : "首队长" ∉ Incident.group) (eq ▸ here))
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
    rcases Incident.back init.1 prev act pc here with old|⟨pt,_⟩
    · obtain ⟨p,xs,read⟩ := ih tr.pc old
      have check := List.all_eq_true.mp group_stable _ tr.mem
      rw [List.contains_iff_mem.mpr old,Bool.not_true,Bool.false_or] at check
      exact ⟨p,xs,(tr.unchanged check).trans read⟩
    obtain ⟨_,_,_,_,_,_,before⟩ := previous init.1 prev tr.pc tr.mem pt
    obtain ⟨xs,table⟩ := origin_tables dec init (a:="0") (by decide) before act pt
    exact ⟨_,_,table.stored⟩

theorem trigger_point (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root t) (act : ActualStep t u n l ms)
    (pt : n.node.point = 312) : ∃ k, t.pc = pcAt k ∧ k ∈ Incident.group := by
  obtain ⟨_,_,_,tr⟩ := act.transit init prev
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp Incident.trigger_points _ tr.mem)).1
  simp only [pt,beq_self_eq_true,Bool.true_or,Bool.not_true,Bool.false_or] at check
  exact ⟨_,tr.pc,List.contains_iff_mem.mp check⟩

theorem panic_positive {xs : List Ledger.Count} (pos : 0 < Ledger.measure (k,"不安") xs) :
    ∃ m, ((k,"不安"),m) ∈ xs := by
  have hit : (k,"不安") ∈ xs.map Prod.fst :=
    Classical.byContradiction fun no => Nat.ne_of_gt pos (Ledger.absent no)
  obtain ⟨⟨key,m⟩,mem,eq⟩ := List.mem_map.mp hit
  change key = _ at eq
  subst key
  exact ⟨m,mem⟩


theorem no_debit312 {xs : List Ledger.Count}
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) (mc : r.m = "MC")
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms) (pt : n.node.point = 312)
    (debit : OnDebit root t 312 snap env (Ledger.cells xs))
    (loss : 0 < Ledger.measure (k,"不安") xs) : False := by
  obtain ⟨m,charged⟩ := panic_positive loss
  obtain ⟨⟨s,pre,rfl,before⟩,cost⟩ := debit
  have pc : ∃ k, s.pc = pcAt k ∧ k ∈ Incident.group := by
    rcases before with ⟨rfl,_⟩|⟨_,_,_,step,point⟩
    · exact trigger_point init.1 reach act pt
    · exact trigger_point init.1 pre step point
  obtain ⟨key,pc,fromGroup⟩ := pc
  obtain ⟨p,rows,table⟩ := trigger_rows dec init pre pc fromGroup
  have visible : (Source.view (snapshot s)).now.lookup "deathOrigins" =
      some (OriginRows r g d p rows) := (visible_lookup (by rfl) _).trans table
  rw [costFormula,if_pos rfl,wizard,unit_call (body:=Dusk.triggerRemoves) ⟨_,_,rfl,rfl,rfl⟩] at cost
  obtain ⟨_,_,_,filter,eq,each⟩ := Event.Routes.each_collected cost
  cases eq
  obtain ⟨item,valid,_⟩ := each _ (List.mem_map_of_mem (f:=Ledger.row) charged)
  obtain ⟨_,_,src,mem,test⟩ := Agree.kept (x:=item) filter ⟨_,_,_,rfl,valid⟩
  rw [field_now visible] at src
  cases src
  obtain ⟨_,_,_,eq,inside⟩ := mem
  unfold OriginRows at eq
  cases eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp inside
  obtain ⟨_,left,right⟩ := equal_values test
  rw [role,E.key,eval.eq_1] at right;cases right
  rw [E.first,eval.eq_4,E.second,eval.eq_4,Rule.Casting.v,eval.eq_2] at left
  have eq : V.key "身份" (deathFace r g d p a) = V.key "身份" "魔术师" := Except.ok.inj left
  exact not_wizard mc (Real.cast dec init) loaded (V.key.inj eq).2

end Joint.ModuleSupport.Origin.Track
