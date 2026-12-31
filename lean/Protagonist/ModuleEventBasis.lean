import Protagonist.ModuleEventQuiet

/-! MZ.R1 的附着与表里计量采用真实提交读面。310 选择时不写两列，
    311 从被冻结的自白整批得到空附着和零增槽。 -/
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

structure Basis (s t : State) : Prop where
  meter : t.now.lookup "meter" = s.now.lookup "meter"
  attached : t.now.lookup "attached" = s.now.lookup "attached"

def meters := E.cond (lt (.n 0) Event.totalGain) (Dusk.up Event.totalGain) (Casting.f "meter")
def attachment := (Casting.f "attached").cat (Event.projectAll Event.batch 5 placeT)

def guards (n : Node) := n.point != 311 ||
  (Rule.Source.prior n "meter" && Rule.Source.prior n "attached" &&
    containsWrite n.effect.patch "meter" meters && containsWrite n.effect.patch "attached" attachment)

theorem guarded : Round.program.nodes.all guards = true := by decide +kernel

theorem Before.basis (h : Before root s t n l env gate dest) : Basis s t := by
  obtain ⟨j,hi,key⟩ := h.key
  obtain ⟨_,patch,q,pre,_⟩ := choice_data h.actual.mem key hi
  exact ⟨same_field h.actual.run (by rw [frame,pre,patch];rfl),
    same_field h.actual.run (by rw [frame,pre,patch];rfl)⟩

theorem previous_basis {r : Lean.Json} {ms : List Message}
    (init : Flow.beginGame Round.program Round.extra r = .ok root)
    (reach : Reach Round.program root t)
    (h : FromStep t n l ms env mid raw old post wire)
    (exec : execute Round.program t n l = .ok u)
    (pt : n.node.point = 311)
    (frozen : t.now.lookup "eventBatch" = some (.many .seq impactT vs))
    (steady : ∀ x ∈ vs, Steady x) : Basis t u := by
  have ok := List.all_eq_true.mp guarded _ h.node
  simp only [guards,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at ok
  have old := (Invariant.reachable_layout init reach).1
  have rows : eval Round.program.library (Source.view mid) env Event.batch =
      .ok (.many .seq impactT vs) := by
    apply field_now
    exact (visible_lookup (by rfl) _).trans ((h.frame (body_of h pt).2.1).trans frozen)
  constructor
  · obtain ⟨val,read,_⟩ := old.1 "meter" _ rfl
    have earlier : (Source.view mid).now.lookup "meter" = some val :=
      (visible_lookup (by rfl) _).trans ((h.frame ok.1.1.1).trans read)
    have compare : eval Round.program.library (Source.view mid) env (lt (.n 0) Event.totalGain) =
        .ok (.b false) := by
      rw [lt,eval.eq_5,no_gain rows steady,E.n,eval.eq_1];rfl
    obtain ⟨_,run,lookup⟩ := Delta.patch_at h exec (containsWrite_mem ok.1.2)
    rw [meters,Death.eval_cond compare,if_neg (by decide),field_now earlier] at run
    cases run
    exact lookup.trans read.symm
  · obtain ⟨_,read,ty⟩ := old.1 "attached" _ rfl
    obtain ⟨xs,rfl,_⟩ := typed_many ty
    have earlier : (Source.view mid).now.lookup "attached" = some (.many .seq placeT xs) :=
      (visible_lookup (by rfl) _).trans ((h.frame ok.1.1.2).trans read)
    have empty := empty_column rows (fun _ m => (steady _ m).attached)
    obtain ⟨_,run,lookup⟩ := Delta.patch_at h exec (containsWrite_mem ok.2)
    rw [attachment,E.cat,Death.eval_at_bin _ (field_now earlier) empty] at run
    simp only [Binary.apply,V.pack,arrange,List.append_nil,Except.ok.injEq] at run
    subst_vars
    exact lookup.trans read.symm

theorem Basis.trans (first : Basis s t) (second : Basis t u) : Basis s u :=
  ⟨second.meter.trans first.meter,second.attached.trans first.attached⟩

theorem Basis.present {x y : Panel} (same : Basis s t)
    (left : Delta.Supplies s.now x) (right : Delta.Supplies t.now y) :
    y.meter = x.meter ∧ (y.attached.lookup a).isSome = (x.attached.lookup a).isSome := by
  have value {s : Panel} (h : Delta.Positive s) :
      (s.attached.lookup a).isSome = true ↔ 0 < (s.attached.lookup a).getD 0 := by
    cases val : s.attached.lookup a with
    | none => simp
    | some n =>
      have inList : (a,n) ∈ s.attached := by
        obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp val
        simp [eq]
      exact iff_of_true rfl (h.2.positive _ inList)
  refine ⟨by rw [left.meter,right.meter,Delta.gauge,Delta.gauge,same.meter],?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [value right.positive,value left.positive,left.attached,right.attached,Delta.hosts,Delta.hosts,
    Invariant.items,Invariant.items,same.attached]

end Joint.ModuleSupport.Origin.Track
