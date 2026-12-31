import Protagonist.ModuleEventScore

/-! G8 读取同区人物。监视者包括自己，禁止判定的预言家排除自己。
    三处对生者序列的存在量化均允许 F4 的不同列表顺序。 -/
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

theorem panel_active (p : Panel) (x : String) : x ∈ p.living ↔ p.live x = true := by
  rw [Panel.living,List.mem_filter]
  refine and_iff_right_of_imp ?_
  intro live
  cases pos : p.places.lookup x with
  | none => simp [Panel.live,Panel.zone,pos,Make.boards,boardNames] at live
  | some z =>
    obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp pos
    rw [eq]
    exact List.mem_map.mpr ⟨(x,z),by simp,rfl⟩

theorem perm_any {α : Type} {xs ys : List α} (perm : xs.Perm ys) (f : α → Bool) :
    xs.any f = ys.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,perm.mem_iff]

theorem TrialView.alive (h : TrialView r g d p snap item) (x : String) (z : V) :
    eval eligibleLib snap (trial x z) (live.has contender) = .ok (.b (p.live x)) := by
  obtain ⟨ys,read,perm⟩ := h.living (trial x z)
  rw [E.has,Death.eval_at_bin _ read candidate_key]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp [perm.mem_iff,panel_active]

theorem TrialView.same_zone (h : TrialView r g d p snap item) (x : String) (z : V) :
    ∃ ys : List String, eval eligibleLib snap (trial x z) (Stock.listAt (atArea contender)) =
        .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧ ys.Perm (p.atZone (p.zone x)) := by
  obtain ⟨_,b⟩ := h.board
  obtain ⟨xs,read,perm⟩ := h.living (trial x z)
  refine ⟨xs.filter (p.zone · == p.zone x),?_,perm.filter _⟩
  refine keep_eval (by decide) read ?_ (by intros;rfl)
  intro a _ vs
  let ctx := ("人",V.key "卡" a)::("累计." ++ "人",V.many .seq cardT vs)::trial x z
  have arg : eval eligibleLib snap ctx (v "人") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  have trial : eval eligibleLib snap ctx contender = .ok (.key "卡" x) := by
    rw [contender,E.first,v,eval.eq_4,eval.eq_2];rfl
  exact cmp (b.region (k:="实区") (by decide) (by decide) arg)
    (b.region (k:="实区") (by decide) (by decide) trial)

def nearby (p : Panel) (x : String) := (p.atZone (p.zone x)).filter (· != x)

theorem TrialView.other (h : TrialView r g d p snap item) (x : String) (z : V) :
    ∃ ys : List String, eval eligibleLib snap (trial x z) (Stock.other contender) =
        .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧ ys.Perm (nearby p x) := by
  obtain ⟨xs,read,perm⟩ := h.same_zone x z
  refine ⟨xs.filter (· != x),?_,perm.filter _⟩
  refine keep_eval (by decide) read ?_ (by intros;rfl)
  intro a _ vs
  let ctx := ("他",V.key "卡" a)::("累计." ++ "他",V.many .seq cardT vs)::trial x z
  have arg : eval eligibleLib snap ctx (v "他") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  have trial : eval eligibleLib snap ctx contender = .ok (.key "卡" x) := by
    rw [contender,E.first,v,eval.eq_4,eval.eq_2];rfl
  exact Death.eval_at_un .not (cmp arg trial)

theorem TrialView.some_role (h : TrialView r g d p snap item)
    (title : String) {src : E} {name : String} (free : "累计." ++ name ≠ name)
    {xs ys : List String} (read : eval eligibleLib snap env src =
      .ok (.many .seq cardT (xs.map (V.key "卡")))) (perm : xs.Perm ys) (sub : ys ⊆ p.living) :
    eval eligibleLib snap env (anyOf name src (Rule.Event.roleIs (v name) title)) =
      .ok (.b (ys.any (fun y => nowRole r g d p y == title))) := by
  rw [← perm_any perm]
  refine role_any free read _ ?_
  intro y m
  refine h.role_is (h.names.active (sub (perm.subset m))) ?_ _
  rw [v,eval.eq_2];simp [List.lookup_cons,need]

end Joint.ModuleSupport.Origin
