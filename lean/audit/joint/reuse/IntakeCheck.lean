import Protagonist.Input

/-! 从实际受理操作提取授权，不从计划的受众字符串推测请求是否经授权。 -/
namespace Audit.Intake
open Joint Lean

variable {α β : Type}

private def post (r : Except String α) (p : α → Prop) : Prop :=
  ∀ y, r = .ok y → p y

private theorem bindOk {r : Except String α} {f : α → Except String β} {p : β → Prop}
    (h : ∀ a, r = .ok a → post (f a) p) : post (r >>= f) p := by
  cases r with
  | error e => intro y hy; contradiction
  | ok a => exact h _ rfl

private theorem ifOk {c : Prop} [Decidable c] {x y : Except String α} {p : α → Prop}
    (h : c → post x p) (g : ¬ c → post y p) : post (if c then x else y) p := by
  split <;> first | apply h; assumption | apply g; assumption

private theorem pureOk {v : α} {p : α → Prop} (h : p v) : post (pure v) p := by
  intro y hy
  cases hy
  exact h

private theorem pureBind {v : α} {f : α → Except String β} {p : β → Prop}
    (h : post (f v) p) : post (pure v >>= f) p := h

private theorem failBind {x : String} {f : α → Except String β} {p : β → Prop} :
    post (throw x >>= f) p := by
  intro y hy
  contradiction

private abbrev Column := Header × View
private abbrev Item := String × Json

private theorem readOk {f : Item → Except String Column}
    (h : ∀ seat v, post (f (seat,v)) (fun col => col.2.seat = seat))
    {ids : List String} {vs : List Json} (len : vs.length = ids.length)
    {cont : List Column → Except String β} {p : β → Prop}
    (next : ∀ cols, (cols.map Prod.snd).map View.seat = ids → post (cont cols) p) :
    post ((ids.zip vs).mapM f >>= cont) p := by
  have allEq (xs : List Item) :
      post (xs.mapM f) (fun cs => (cs.map Prod.snd).map View.seat = xs.map Prod.fst) := by
    induction xs with
    | nil => rw [List.mapM_nil]; exact pureOk rfl
    | cons x xs ih =>
      obtain ⟨s,v⟩ := x
      rw [List.mapM_cons]
      apply bindOk
      intro b hb
      apply bindOk
      intro ys hy
      apply pureOk
      have head := h s v b hb
      have tail := ih ys hy
      simp only [List.map_cons,head,tail]
  apply bindOk
  intro cols hc
  apply next
  exact (allEq (ids.zip vs) cols hc).trans
    (List.map_fst_zip (l₁ := ids) (l₂ := vs) (by omega))

private theorem afterGroups (xs : List Column) (groups : List (List Nat)) (n : Nat) :
    (((xs.zipIdx n).map fun ((h,v),k) => (h,{v with counts := groupColumn groups k})).map
      Prod.snd).map View.seat = (xs.map Prod.snd).map View.seat := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [List.zipIdx_cons,List.map_cons,ih]

def permission (j : Json) : Except String Bool :=
  if (j.getObjVal? "authorized").isOk then j.getObjValAs? _ "authorized" else pure false

def authorized (j : Json) (q : Query) :=
  ∃ allow, j.getObjValAs? String "audience" = .ok q.audience ∧
    permission j = .ok allow ∧ seatsFor q.audience allow = .ok (q.target.map View.seat)

def safe (j : Json) : Joint.Intake → Prop
  | .accepted q | .conflict q _ => authorized j q
  | .outside => True

set_option maxHeartbeats 500000 in
theorem intake_ok (j : Json) : post (intake j) (safe j) := by
  dsimp only [intake]
  apply bindOk
  intro a ha
  apply ifOk
  all_goals
    intro hp
    apply bindOk
    intro allow h
    have hallow : permission j = .ok allow := by
      unfold permission
      split <;> first | exact h | contradiction
    apply bindOk
    intro ids he
    apply bindOk
    intro vs hv
    apply ifOk
    case g => intro; exact failBind
    intro len
    apply pureBind
    refine readOk ?_ (eq_of_beq len) ?_
    · intro s v
      apply bindOk
      intro _ _
      dsimp only
      cases v.getObjVal? "seat"
      all_goals try apply ifOk
      all_goals first | intro; exact failBind | (intro; apply pureBind) | apply pureBind
      all_goals
        apply bindOk
        intro _ _
        apply bindOk
        intro _ _
        apply bindOk
        intro _ _
        apply ifOk
        · intro; apply pureBind; exact pureOk rfl
        · intro; exact failBind
    intro cols hc
    apply bindOk
    intro groups hg
    have seats := (afterGroups cols groups 0).trans hc
    have yes (q : Query) (a1 : q.audience = a) (a2 : q.target.map View.seat = ids) :
        authorized j q := by
      exact ⟨allow,a1.symm ▸ ha,hallow,by rw [a1,a2]; exact he⟩
    split
    · apply ifOk
      · intro; exact pureOk True.intro
      intro
      apply pureBind
      apply ifOk
      · intro; apply pureOk; exact yes _ rfl seats
      intro
      apply pureBind
      apply ifOk
      · intro
        apply ifOk
        · intro; apply pureOk; exact yes _ rfl seats
        · intro; apply pureBind; apply pureOk; exact yes _ rfl seats
      · intro; apply pureBind; apply pureOk; exact yes _ rfl seats
    · intro _ e; contradiction

theorem accepted {j : Json} {q : Query} (h : intake j = .ok (.accepted q)) :
    authorized j q := intake_ok j _ h

theorem conflict {j : Json} {q : Query} {why : String}
    (h : intake j = .ok (.conflict q why)) : authorized j q := intake_ok j _ h

theorem explicitJoint {j : Json} {q : Query} (h : authorized j q)
    (joint : q.audience = "joint") :
    j.getObjValAs? Bool "authorized" = .ok true ∧ q.target.map View.seat = ["0","1","2"] := by
  obtain ⟨allow,_,perm,grant⟩ := h
  rw [joint] at grant
  cases allow with
  | false =>
    change Except.error "需指定主人公单席或明示联合授权" = _ at grant
    contradiction
  | true =>
    change Except.ok ["0","1","2"] = _ at grant
    unfold permission at perm
    split at perm
    · exact ⟨perm,(Except.ok.inj grant).symm⟩
    · change Except.ok false = _ at perm
      cases perm

theorem sameOwner {q old : Query} (h : q.extendsOld old = true) :
    q.audience = old.audience ∧ q.target.map View.seat = old.target.map View.seat := by
  simp only [Query.extendsOld, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.2⟩

#print axioms accepted
#print axioms conflict
#print axioms explicitJoint
#print axioms sameOwner
end Audit.Intake
