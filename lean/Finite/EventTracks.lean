import Finite.EventEval

/-! 以任意个当事人的冻结实参代入 G8.余段。其它分量不参与段序运算。-/
namespace Rule.Event
open Casting Death

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def wrap (cells : List V) (tail : V) := cells.foldr V.pair tail

private theorem after_eq (n : Nat) (term : E) :
    afterCols (n+1) term = afterCols n term.second := by
  unfold afterCols
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons,List.foldl_map,Function.comp_def]

theorem eval_after {lib s env term} (cells : List V) (tail : V)
    (hx : eval lib s env term = .ok (wrap cells tail)) :
    eval lib s env (afterCols cells.length term) = .ok tail := by
  induction cells generalizing term with
  | nil => exact hx
  | cons a as ih =>
    rw [List.length_cons,after_eq]
    exact ih (eval_at_un .snd hx)

structure Motion where
  before : Schedule
  next : Option String
  other : Nat → V
  rest : V

def Motion.extra (m : Motion) := (List.range 15).map m.other
def Motion.payload (m : Motion) := wrap m.extra (.pair (routeV m.next) m.rest)
def Motion.after (m : Motion) := successor m.before m.next
def tracksV (ms : List Motion) := V.many .seq planT (ms.map (planV ∘ Motion.before))
def selectedV (ms : List Motion) := V.many .seq impactT (ms.map Motion.payload)
def outputV (ms : List Motion) := V.many .seq planT (ms.map (planV ∘ Motion.after))

private theorem chosen_exact {lib s env term} {m : Motion}
    (hx : eval lib s env term = .ok m.payload) :
    eval lib s env (col 15 term) = .ok (routeV m.next) := by
  have h := eval_after m.extra (.pair (routeV m.next) m.rest) hx
  rw [show m.extra.length = 15 by simp [Motion.extra]] at h
  exact eval_at_un .fst h

private theorem index_map {lib s env src position d} {ms : List Motion} {project : Motion → V}
    {t i fallback}
    (h : eval lib s env src = .ok (.many .seq t (ms.map project)))
    (hi : eval lib s env position = .ok (.n i)) (small : i < ms.length)
    (hd : eval lib s env d = .ok fallback) :
    eval lib s env (atIndex src position d) = .ok (project ms[i]) := by
  rw [index_exact h hi hd]
  simp [List.getElem?_eq_getElem small]

private def chosenExpr := col 15 (atIndex (v "各项") slot (Impact.data {}))
private def eachExpr := E.call advanceOne.key (track.pair chosenExpr)

def frozenEnv (ms : List Motion) := [("各项",selectedV ms)]
def eachEnv (ms : List Motion) (i : Nat) (pre : List V) : Row :=
  ("当事序",.n i)::("累计.当事序",.many .seq planT pre)::frozenEnv ms

theorem read_tracks {s : Snapshot} {ms : List Motion}
    (frozen : s.now.lookup "eventTracks" = some (tracksV ms)) (lib : Library) (env : Row) :
    eval lib s env tracks = .ok (tracksV ms) := by
  rw [tracks,f,eval,readAt,frozen]
  rfl

private theorem frozen_choice (lib : Library) (s : Snapshot) (ms : List Motion)
    (i : Nat) (pre : List V) (hi : i < ms.length) :
    eval lib s (eachEnv ms i pre) chosenExpr = .ok (routeV ms[i].next) := by
  have cells : eval lib s (eachEnv ms i pre) (v "各项") = .ok (selectedV ms) := by
    rw [v,eval]; rfl
  have ix : eval lib s (eachEnv ms i pre) slot = .ok (.n i) := by
    rw [slot,v,eval]; rfl
  have hd : ∃ fallback, eval lib s (eachEnv ms i pre) (Impact.data {}) = .ok fallback := by
    simp only [Impact.data,List.foldr_cons,List.foldr_nil,E.pair,Stock.noCounts,noLoc,Death.empty,
      noExposure,noAreas,noItems,E.n,E.b,noEvent,noCard,noSeat,noMessages,E.empty,eval]
    exact ⟨_,rfl⟩
  obtain ⟨_,hd⟩ := hd
  exact chosen_exact (index_map cells ix hi hd)

private theorem each_exact {lib ds rs : Library} {s : Snapshot} {ms : List Motion} (i : Nat)
    (pre : List V) (hi : i < ms.length)
    (single : locate advanceOne.key lib = some (advanceOne,ds))
    (addr : locate plans.key ds = some (plans,rs))
    (frozen : s.now.lookup "eventTracks" = some (tracksV ms)) :
    eval lib s (eachEnv ms i pre) eachExpr = .ok (planV ms[i].after) := by
  let env := eachEnv ms i pre
  have ix : eval lib s env slot = .ok (.n i) := by rw [slot,v,eval]; rfl
  have hd : eval lib s env noPlan = .ok (planV []) := by rw [noPlan,E.empty,eval]; rfl
  have ht : eval lib s env track = .ok (planV ms[i].before) :=
    index_map (read_tracks frozen lib env) ix hi hd
  have pair : eval lib s env (track.pair chosenExpr) = .ok (argV ms[i].before ms[i].next) :=
    eval_at_bin .pair ht (frozen_choice _ _ _ _ _ hi)
  exact (eval_at_call pair single).trans (advance_exact _ _ _ addr)

private def outputAt (ms : List Motion) (i : Nat) : V :=
  if h : i < ms.length then planV ms[i].after else planV []

private theorem output_eq (ms : List Motion) :
    (List.range ms.length).map (outputAt ms) = ms.map (planV ∘ Motion.after) := by
  apply List.ext_getElem
  · simp
  · intro i _ right
    have hi : i < ms.length := by simpa using right
    simp [outputAt,hi]

theorem advancing_exact {lib ds rs : Library} {s : Snapshot} {ms : List Motion}
    (single : locate advanceOne.key lib = some (advanceOne,ds))
    (addr : locate plans.key ds = some (plans,rs))
    (frozen : s.now.lookup "eventTracks" = some (tracksV ms)) :
    eval lib s (frozenEnv ms) advancing.body = .ok (outputV ms) := by
  have count : eval lib s (frozenEnv ms) tracks.size = .ok (.n ms.length) := by
    rw [E.size,eval_at_un .len (read_tracks frozen _ _)]
    simp [Unary.apply,tracksV]
  have ix : eval lib s (frozenEnv ms) tracksIndex =
      .ok (.many .seq .nat ((List.range ms.length).map V.n)) := eval_at_un .range count
  change eval lib s _ (collect "当事序" tracksIndex planT eachExpr) = _
  rw [outputV,← output_eq]
  apply collect_exact _ _ _ V.n (outputAt ms) (by decide) _ ix
  intro i h pre
  have hi := List.mem_range.mp h
  rw [outputAt,dif_pos hi]
  exact each_exact _ _ hi single addr frozen

theorem advances_together {ms : List Motion} :
    Parallel (ms.map Motion.before) (ms.map Motion.after) := by
  induction ms with
  | nil => exact .empty
  | cons m ms ih =>
    exact .more advance_relation ih

theorem evaluated_tracks {s : Snapshot} {ms : List Motion} {n : Nat} (env : Row)
    (frozen : s.now.lookup "eventTracks" = some (tracksV ms))
    (h : Trace n (ms.map Motion.before)) :
    eval library s env (.call advancing.key (.lit (selectedV ms))) = .ok (outputV ms) ∧
    Trace (n+1) (ms.map Motion.after) ∧
    (n+1 ≥ stageCount → ∀ m ∈ ms, m.after = []) := by
  have step := Trace.step h advances_together
  refine ⟨?_,step,?_⟩
  · let rest := [advanceOne] ++ definitions
    have arg : eval library s env (.lit (selectedV ms)) = .ok (selectedV ms) := by rw [eval]; rfl
    have entry : locate advancing.key library = some (advancing,rest) := by rfl
    have single : locate advanceOne.key rest = some (advanceOne,definitions) := by rfl
    have addr : locate plans.key definitions =
        some (plans,[getActors,eligible] ++ recipes.flatMap Recipe.formulae) := by rfl
    exact (eval_at_call arg entry).trans (advancing_exact single addr frozen)
  · intro last m hm
    apply Decidable.byContradiction
    intro active
    exact Nat.not_lt_of_ge last (address_valid step (List.mem_map.mpr ⟨m,hm,rfl⟩) active)

end Rule.Event
