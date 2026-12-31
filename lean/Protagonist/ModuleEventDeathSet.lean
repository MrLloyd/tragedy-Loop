import Protagonist.ModuleEventBalance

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

/-! 复活过滤只删旧尸。对原先未死者，公开死亡名单与冻结死亡边完全等价。 -/
open Rule.Death Rule.Friendly.Evidence
variable {b : FrozenInput} {ps ds gs ys : List V} {amount : Nat} {hero : V}
  {xs : List String} {p p' : Panel}

theorem fresh_iff {x : V}
    (stored : snap.now.lookup "frozenDeath" =
       some (.pair (.many .set cardT ds) (.pair (.many .bag cardT gs) hero)))
    (alive : x ∉ Invariant.items snap.now "dead")
    (run : eval lib snap env Death.deadAfter = .ok (.many .seq cardT ys)) :
    x ∈ ys ↔ x ∈ ds := by
  have edge : eval lib snap env newDeaths = .ok (.many .seq cardT ds) := by
    rw [newDeaths,Death.frozen,eval.eq_4,E.first,eval.eq_4,field_now stored]
    rfl
  rw [Death.deadAfter,Death.union,Casting.unique,eval.eq_4,eval.eq_4,E.cat,eval.eq_5,edge] at run
  obtain ⟨_,cat,last⟩ := ok_bind run
  obtain ⟨_,cat,pack⟩ := ok_bind cat
  obtain ⟨_,original,mix⟩ := ok_bind cat
  obtain ⟨_,_,rest,read,rfl,sub⟩ := Ledger.keep_sublist original
  rw [f,eval.eq_3,readAt] at read
  rw [Invariant.items,need_hit read] at alive
  have no : x ∉ rest := fun m => alive (sub.subset m)
  cases mix;cases pack;cases last
  simp [V.pack,arrange,no]

theorem newly_dead (init : Start q (d.json r g) root)
    (before : Before root s t sel lbl en gate dest)
    (act : Delta.ActualStep t u n l ms) (pt : n.node.point = 311)
    (h : FromStep t n l ms env mid raw old post wire)
    (stored : mid.now.lookup "frozenDeath" =
       some (.pair (.many .set cardT ds) (.pair (.many .bag cardT gs) hero)))
    (oldSites : Delta.Sites t.now p) (newSites : Delta.Sites u.now p')
    (alive : k ∉ p.dead) : k ∈ p'.dead ↔ cardV k ∈ ds := by
  have reach := Reach.extend before.prev before.actual.raw
  obtain ⟨_,run,get⟩ := Delta.patch_at h act.ran (containsWrite_mem (submit_cases h.node pt).1.2)
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init.1 (.extend reach act.edge)).1.1 "dead" _ rfl
  change u.now.lookup "dead" = _ at read
  rw [get] at read;cases read
  obtain ⟨_,rfl,_⟩ := typed_many ty
  obtain ⟨_,_,body⟩ := extracted Position.Dead.dead_link run
  have save : (Source.view mid).now.lookup "frozenDeath" = _ :=
    (visible_lookup (t:=Death.changesTy) (by rfl) _).trans stored
  have notYet : cardV k ∉ Invariant.items (Source.view mid).now "dead" := by
    rw [Invariant.items,board_visible _ "dead" (by decide),
      h.frame (List.all_eq_true.mp (submit_cases h.node pt).1.1.1 "dead" (by decide))]
    exact fun m => alive ((oldSites.dead _).mpr m)
  rw [newSites.dead,Invariant.items,get]
  exact fresh_iff save notYet body

theorem typed_costs (init : Start q (d.json r g) root)
    (before : Before root s t sel lbl en gate dest)
    (h : FromStep t n l ms env mid raw old post wire)
    (stored : mid.now.lookup "frozenDeath" =
       some (.pair (.many .set cardT ds) (.pair (.many .bag cardT gs) hero))) :
    Elements gs cardT := by
  have reach := Reach.extend before.prev before.actual.raw
  obtain ⟨_,_,put⟩ := h.before
  have full := install_complete (Invariant.reachable_layout init.1 reach).1 put
  obtain ⟨_,look,typed⟩ := full.1 "frozenDeath" _ rfl
  rw [stored] at look;cases look
  obtain ⟨_,_,eq,_,more⟩ := typed_pair typed
  cases eq
  obtain ⟨_,_,eq,bag,_⟩ := typed_pair more
  cases eq
  obtain ⟨_,eq,all⟩ := typed_many bag
  cases eq
  exact all

end Joint.ModuleSupport.Origin.Track
