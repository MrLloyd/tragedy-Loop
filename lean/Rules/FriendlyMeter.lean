import Rules.FriendlyReviewMarker

namespace Rule.Friendly.Evidence.Meter
open Space Safety Cost Machine Casting Round Deal
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def WM (r : Row) := r.lookup "m" = some (.key "模组" "WM")
def Present (r : Row) := ∃ v, r.lookup "meter" = some (.just v)
def HasMeter (s : State) := WM s.now → Present s.now

def heads := ["G5.复槽","G5.初槽","G9.强制槽","WM.I9/槽"]
def solid : E → Bool
  | .un .just _ => true
  | .field .now k => k == "meter"
  | .bind _ _ body => solid body
  | .cond g x y => (solid x && solid y) || sameE (.cond g x y) initialMeter
  | _ => false

def checkedExpr : E → Bool
  | .call k _ => heads.contains k
  | x => solid x
def checkedEntry (x : String × E) := (x.1 != "m") && (x.1 != "meter" || checkedExpr x.2)
def points := [6,90,11,109,500,503,509,510,301,311,312,201,231,216,233,222]
def access (pt : Nat) := (grant program.schema pt .now "m").isSome &&
    (grant program.schema pt .now "meter").isSome
def safeAt (n : Node) := (n.effect.pre ++ n.effect.patch).all checkedEntry &&
    (!((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "meter" || points.contains n.point)
theorem grants : points.all access := by decide +kernel
theorem nodes : program.nodes.all safeAt := by decide +kernel
theorem roots : program.library.all (fun d => !heads.contains d.key || solid d.body) := by decide +kernel

theorem initial {lib} {s : Snapshot} {env value} (wm : WM s.now) (run : eval lib s env initialMeter = .ok value) :
    value = .just (.n 0) := by
  unfold WM at wm
  rw [initialMeter,eval.eq_6,E.has,eval.eq_5,f,eval.eq_3,readAt,wm,klist,eval.eq_1] at run
  have ok : ([V.key "模组" "WM",.key "模组" "AHR",.key "模组" "MC"].contains (.key "模组" "WM")) =
      true := by simp
  simp only [E.n,eval.eq_4,eval.eq_1,Bind.bind,Except.bind,Unary.apply,Binary.apply,need,
    Pure.pure,Except.pure,List.map_cons,List.map_nil,ok,if_true] at run
  exact (Except.ok.inj run).symm

theorem forced {lib} {s : Snapshot} {env value e} (wm : WM s.now) (has : Present s.now)
    (safe : solid e) (run : eval lib s env e = .ok value) : ∃ x, value = .just x := by
  induction e generalizing env with
  | un op x ih =>
    cases op <;> try cases safe
    rw [eval.eq_4] at run
    obtain ⟨v,_,applied⟩ := ok_bind run
    cases applied
    exact ⟨_,rfl⟩
  | field w k =>
    cases w <;> try cases safe
    simp [solid] at safe
    subst k
    obtain ⟨v,read⟩ := has
    rw [eval.eq_3,readAt,read] at run
    cases run
    exact ⟨_,rfl⟩
  | bind k x b ih jh =>
    rw [eval.eq_7] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    exact jh safe run
  | cond g x y ih jh kh =>
    simp only [solid,Bool.or_eq_true,Bool.and_eq_true] at safe
    rcases safe with ⟨a,b⟩|init
    · obtain ⟨c,_,r⟩ := Log.cond_value run
      cases c
      · exact kh b r
      · exact jh a r
    · rw [sameE_eq init] at run
      exact ⟨_,initial wm run⟩
  | _ => cases safe

theorem eval_meter {s : Snapshot} {env e value} (wm : WM s.now) (has : Present s.now)
    (valid : checkedExpr e) (run : eval program.library s env e = .ok value) : ∃ x, value = .just x := by
  match e with
  | .call k arg =>
    rw [eval.eq_9] at run
    obtain ⟨v,_,r⟩ := ok_bind run
    split at r <;> try contradiction
    rename_i d ds eq
    have located : ∀ lib, locate k lib = some (d,ds) → d ∈ lib ∧ d.key = k := by
      intro lib found
      induction lib with
      | nil => cases found
      | cons q qs ih =>
        rw [locate] at found
        split at found
        · rename_i h
          cases found
          exact ⟨List.mem_cons_self ..,eq_of_beq h⟩
        · exact ⟨List.mem_cons_of_mem _ (ih found).1,(ih found).2⟩
    obtain ⟨mem,key⟩ := located _ eq
    have solidBody := List.all_eq_true.mp roots d mem
    change heads.contains k = true at valid
    rw [key,valid] at solidBody
    exact forced wm has solidBody r
  | .field .. | .lit _ | .un .. | .bin .. | .cond .. | .bind .. | .fold .. | .var _ =>
    exact forced wm has valid run

end Rule.Friendly.Evidence.Meter
