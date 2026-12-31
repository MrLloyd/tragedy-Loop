import Protagonist.ModuleRoundConditions
import Protagonist.ModuleEventBefore

/-! 待授牌第十三列的独立来源检查。逐实际段、选择分量和隔离路径排除非遗言生效。 -/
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
open Rule.Source Rule.Agree KeyImpact
open Origin.Track
def NoWill (key : String) := key ≠ "AHR.E10" ∧ key ≠ "LL.E10"
def giftColumn := List.replicate 13 Way.right ++ [Way.left]
def Column (b : Bool) (x : V) := InPath (· = V.b b) giftColumn x
def slotBit (b : Bool) (term : E) (ds : List Way) := ds.isEmpty && sameE term (.b b)
def slotRead (b : Bool) (term : E) (ds : List Way) :=
  ds.isEmpty && Rule.Source.inspect (slotBit b) term giftColumn
def controlled (b : Event.Recipe) := b.formulae.all fun f => match f.body with
  | .bind _ raw _ => Rule.Source.inspect (slotRead false) raw rowPath ||
      b.keys.all (fun k => k == "AHR.E10" || k == "LL.E10")
  | _ => false

theorem all_effects : Event.recipes.all controlled = true := by decide +kernel

variable {term : E} {out : V} {ds : List Way} {bit : Bool}
theorem checked (cert : Rule.Source.inspect (slotRead bit) term ds = true)
    (run : eval lib snap env term = .ok out) : InPath (Column bit) ds out := by
  apply inspect_ok (valid := fun _ => True) _ _ cert trivial run
  · intros;trivial
  · intro env _ e path good val read
    simp only [slotRead,Bool.and_eq_true,List.isEmpty_iff] at good
    rw [good.1]
    change InPath (· = V.b bit) giftColumn val
    apply inspect_ok (valid := fun _ => True) _ _ good.2 trivial read
    · intros;trivial
    · intro ctx _ arg ds tag v ok
      simp only [slotBit,Bool.and_eq_true,List.isEmpty_iff] at tag
      rw [sameE_eq tag.2,E.b,eval.eq_1] at ok
      cases ok
      rw [tag.1];rfl

theorem ignored (snap : Snapshot) : Accepted NoWill snap (Column false) := by
  intro recipe inside k mem permitted f part tail body i indexOk link eq result run
  have cert := List.all_eq_true.mp (List.all_eq_true.mp all_effects _ inside) _ part
  rw [eq] at cert
  simp only [Rule.Joint.optionalEmpty,Bool.or_eq_true] at cert
  rcases cert with silent|keys
  · exact checked silent run
  have conflict := List.all_eq_true.mp keys k mem
  simp [permitted.1,permitted.2] at conflict

theorem selected_false (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root t) (pc : t.pc = pcAt n.node.key)
    (mem : n.node ∈ program.nodes) (pt : n.node.point = 311)
    (absent : ∀ ⦃s n l env gate dest⦄, Track.Before root s t n l env gate dest →
       Track.Stored NoWill s.now) : Batch (Column false) t.now := by
  obtain ⟨s,_,_,_,_,_,h⟩ := Track.previous init reach pc mem pt
  obtain ⟨_,hi,key⟩ := h.key
  have held := absent h
  refine selected h.actual.run h.actual.mem key hi held ⟨by decide,by decide⟩ ?_ (ignored _) ?_
  · intro lib snap env out read
    exact checked (by decide +kernel) read
  · intro ctx y h
    exact checked (by decide +kernel) h


abbrev beforeWish := earlier ++ [seqT (.pair cardT roleT)] ++ later.take 8

theorem bit_observed {x} (ty : Typed x Event.impactT) (marker : Column bit x)
    (read : eval lib snap env term = .ok x) :
    eval lib snap env (Event.col 13 term) = .ok (.b bit) := by
  obtain ⟨y,ok,tail⟩ := tail_at beforeWish
    (ty := (later.drop 8).foldr Ty.pair (seqT Deal.msgT)) ty
  obtain ⟨a,b,rfl,_⟩ := typed_pair ok
  have flag : a = .b bit := tail.path (ds := [.left]) (P := (· = .b bit)) marker a b rfl
  change eval _ _ _ (Event.col beforeWish.length term) = _
  rw [Event.col,E.first,eval.eq_4,tail.read read]
  subst a; rfl

theorem batch_value (full : Rule.Space.Safety.Covers program.schema s.now)
    (seen : snap.now.lookup "eventBatch" = s.now.lookup "eventBatch")
    (batch : Batch (Column bit) s.now) :
    eval lib snap env (Event.any 13) =
      .ok (.b (!(Invariant.items s.now "eventBatch").isEmpty && bit)) := by
  obtain ⟨_,look,typed⟩ := full "eventBatch" _ rfl
  obtain ⟨xs,rfl,types⟩ := typed_many typed
  obtain ⟨_,hit,marker⟩ := batch
  cases Option.some.inj (look.symm.trans hit)
  have val : xs.any (fun _ => bit) = (!xs.isEmpty && bit) := by
    cases xs <;> cases bit <;> simp
  rw [Invariant.items,look,←val]
  apply Origin.any_of (by decide) (field_now (seen.trans look))
  intro x m
  exact bit_observed (types _ m) (marker x ⟨_,_,_,rfl,m⟩)
    (by rw [Casting.v,eval.eq_2];rfl)

end Joint.ModuleSupport.Delta.StartRound
