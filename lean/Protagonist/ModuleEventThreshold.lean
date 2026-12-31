import Protagonist.ModuleEventPhysical

/-! 角色门槛查表与真实 G8 求值一致。仙人另读合法制作附参，
    缺值时沿用原传播的保守上下界，不假定缺值代表零。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {p : Panel} {w : Row} {x : String} {z : V} {item : Item}

variable {lib : Library} {limit : Nat}

def thresholdBody (a : E) :=
  let row := v "角色表"
  E.cond (row.first.eq a) (Casting.get (charLimit row) (.n 0)) (v "限")

def fieldLimit (a : E) := E.fold "角色表" "限" (.lit Constants.characters) (.n 0) (thresholdBody a)

def idle : Snapshot := ⟨[],[],[],[]⟩

theorem fixed_step (lib : Library) (snap : Snapshot) (x : String) (z : V) (acc row : V) :
    eval lib snap (("角色表",row)::("限",acc)::trial x z) (thresholdBody contender) =
      eval [] idle [("角色表",row),("限",acc)] (thresholdBody (Casting.card x)) := by
  have arg : eval lib snap (("角色表",row)::("限",acc)::trial x z) contender = .ok (.key "卡" x) := by
    rw [contender,E.first,v,eval.eq_4,eval.eq_2];rfl
  simp only [thresholdBody,E.eq,E.first,E.second,charLimit,eval.eq_6,eval.eq_4,eval.eq_5,
    Casting.get,E.n,Casting.card,E.key,eval.eq_1,arg,v,eval.eq_2]
  rfl

theorem fixed_table (lib : Library) (snap : Snapshot) (x : String) (z : V) :
    eval lib snap (trial x z) (fieldLimit contender) =
      eval [] idle [] (fieldLimit (Casting.card x)) := by
  have rows : (fun acc row => eval lib snap (("角色表",row)::("限",acc)::trial x z) (thresholdBody contender)) =
      (fun acc row => eval [] idle [("角色表",row),("限",acc)] (thresholdBody (Casting.card x))) :=
    funext (fun acc => funext (fixed_step lib snap x z acc))
  rw [fieldLimit,fieldLimit,eval.eq_8,eval.eq_8,rows,eval.eq_1,eval.eq_1,E.n,eval.eq_1,eval.eq_1]

theorem known_limit (read : limits.lookup x = some limit) :
    eval [] idle [] (Rule.Event.threshold (Casting.card x)) = .ok (.n limit) := by
  have mem : (x,limit) ∈ limits := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp read
    rw [eq];simp
  obtain ⟨k,_,eq⟩ := List.mem_filterMap.mp mem
  split at eq
  · rename_i n val
    cases eq
    exact val
  · contradiction

theorem as_card (lib : Library) (snap : Snapshot) (x : String) :
    eval lib snap env (Casting.card x) = .ok (.key "卡" x) := by rw [Casting.card,E.key,eval.eq_1];rfl

theorem trial_eq (lib : Library) (snap : Snapshot) (x : String) (z : V) (k : String) :
    eval lib snap (trial x z) (contender.eq (Casting.card k)) = .ok (.b (x == k)) := by
  rw [E.eq,Death.eval_at_bin _ candidate_key (as_card _ _ _)]
  simp only [Binary.apply,Death.key_test]

theorem threshold_known (lib : Library) (snap : Snapshot) (z : V) (ne : x ≠ "仙人")
    (read : limits.lookup x = some limit) :
    eval lib snap (trial x z) (Rule.Event.threshold contender) = .ok (.n limit) := by
  have original := known_limit read
  have check : eval [] idle [] ((Casting.card x).eq (Casting.card "仙人")) = .ok (.b false) := by
    rw [E.eq,Death.eval_at_bin _ (as_card _ _ _) (as_card _ _ _)]
    simp only [Binary.apply,Death.key_test,show (x == "仙人") = false by simp [ne]]
  rw [Rule.Event.threshold,Death.eval_cond check,if_neg (by decide)] at original
  rw [Rule.Event.threshold,Death.eval_cond (trial_eq _ _ _ _ _),if_neg (by simp [ne])]
  exact (fixed_table lib snap x z).trans original

def listedLimit (scope : Scope) (x : String) :=
  if x == "仙人" then optionNumber scope.extras "limit" else limits.lookup x

theorem trial_limit (extras : snap.now.lookup "extra.limit" = some (CastWire.natField d.ex "limit"))
    (read : listedLimit (exactScope r g d) x = some limit) (lib : Library) (z : V) :
    eval lib snap (trial x z) (Rule.Event.threshold contender) = .ok (.n limit) := by
  by_cases sage : x = "仙人"
  · subst x
    change (d.ex.getObjValAs? Nat "limit").toOption = some limit at read
    rw [CastWire.natField,read] at extras
    rw [Rule.Event.threshold,Death.eval_cond (trial_eq _ _ _ _ _),if_pos (by decide),Casting.get,
      ex,eval.eq_5,E.n,eval.eq_1]
    have get : eval lib snap (trial "仙人" z) (f ("extra." ++ "limit")) = .ok (V.just (.n limit)) :=
      field_now extras
    rw [get];rfl
  · exact threshold_known lib snap z sage (by simpa [listedLimit,sage] using read)

end Joint.ModuleSupport.Origin
