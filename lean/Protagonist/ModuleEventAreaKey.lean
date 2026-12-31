import Protagonist.ModuleEventProductSize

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


/-! 逐个检查区域绑定的分量库。事件空段、补空选择和隔离分量
    均不可能增加死亡请求。 -/
open Rule.Space Rule.Event.Evidence Rule.Death
variable {z actor key : String} {item : Item} {x : V}

def boundTo (z k : String) := (Item.mk k "").area? = some z
def AreaKey (z k : String) := k = "" ∨ boundTo z k
def stageName (z : String) := if z == "医院" then "G8.医院事故/1" else "G8.恐怖袭击/1"
def areaLib (z : String) := suffix stageLib (stageName z)
def AreaStage (snap : Snapshot) (z : String) (x : V) :=
  Steady x ∨ ∃ j result meta, eval (areaLib z) snap (args j) (Event.areaImpact z) = .ok result ∧
    Has (.pair meta x) result

theorem bound_mem (h : item.area? = some z) :
    ∃ b ∈ Death.bindings, b.key = item.key ∧ b.zone = z := by
  rw [Item.area?] at h
  cases found : Death.bindings.find? (·.key == item.key) with
  | none => rw [found] at h;contradiction
  | some b =>
    rw [found] at h
    have seen := List.find?_some found
    exact ⟨b,List.mem_of_find?_eq_some found,beq_iff_eq.mp seen,Option.some.inj h⟩

theorem area_facts (h : item.area? = some z) :
    item.crowd = false ∧ z ∈ boardNames ∧ (z = "医院" ∨ z = "都市") := by
  have valid : ∀ b ∈ Death.bindings, (Item.mk b.key "").crowd = false ∧ b.zone ∈ boardNames ∧
      (b.zone = "医院" ∨ b.zone = "都市") := by decide +kernel
  obtain ⟨b,m,eq,rfl⟩ := bound_mem h
  have data := valid b m
  rw [eq] at data
  exact data

theorem area_closed (z : String) : Closed (AreaKey z) := by
  have valid : ∀ x ∈ Event.calls, x.1 ≠ "" ∧ (Item.mk x.1 "").area? = none := by decide +kernel
  intro x y m good
  have ok := valid _ m
  rcases good with rfl|h
  · exact False.elim (ok.1 rfl)
  rw [boundTo,ok.2] at h;contradiction

def byArea (b : Event.Recipe) := b.keys.all fun k =>
  k != "" && match (Item.mk k "").area? with
    | none => true
    | some z => b.formulae.all fun f => f.key == stageName z &&
      match f.body with
      | .bind _ e _ => sameE e (Event.areaImpact z)
      | _ => false

theorem zone_recipes : Event.recipes.all byArea = true := by decide +kernel

theorem area_accept (z : String) (snap : Snapshot) :
    Accepted (AreaKey z) snap (AreaStage snap z) := by
  intro b inside k mem allowed f part tail body i _ link eq result run
  have cert := List.all_eq_true.mp (List.all_eq_true.mp zone_recipes _ inside) _ mem
  obtain ⟨nonempty,table⟩ := Bool.and_eq_true_iff.mp cert
  have yes := allowed.resolve_left (bne_iff_ne.mp nonempty)
  unfold boundTo at yes
  rw [yes] at table
  obtain ⟨code,formula⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table _ part)
  rw [eq] at formula
  have same : areaLib z = tail := by rw [areaLib,suffix,←beq_iff_eq.mp code,link];rfl
  rw [sameE_eq formula] at run
  rintro part used meta x rfl
  exact .inr ⟨i,result,meta,same.symm ▸ run,used⟩

structure AreaLinks (lib : Library) : Prop where
  plot : LinkedPlot lib
  area : ∃ inner ld gd pd xd, locate areaEffect.key lib = some (areaEffect,inner) ∧
    locate level.key inner = some (level,ld) ∧ locate gather.key inner = some (gather,gd) ∧
    locate Death.plot.key inner = some (Death.plot,pd) ∧ locate Death.location.key gd = some (Death.location,xd)

theorem area_links (zone : z = "医院" ∨ z = "都市") : AreaLinks (areaLib z) := by
  rcases zone with rfl|rfl <;>
    exact ⟨⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,_,rfl⟩,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩

def rawArea (z : String) := E.call Death.areaEffect.key
  ((Deal.area z).pair (Event.fresh.pair (Casting.expr "G10.实参").second))

theorem AreaStage.effect (h : AreaStage snap z x) :
    Steady x ∨ ∃ j, eval (areaLib z) snap (args j)
      (Event.Impact.data {deaths:=rawArea z}) = .ok x := by
  rcases h with empty|⟨j,result,meta,run,hit⟩
  · exact .inl empty
  have val := Rule.Friendly.Evidence.Gift.one_value run hit
  obtain ⟨_,_,_,read,eq⟩ := Event.Routes.pair_run val
  cases eq;exact .inr ⟨_,read⟩

end Joint.ModuleSupport.Origin.Track
