import Protagonist.ModuleTransport

/-! 事件进入的两种界限。公告发生时只要求上界可能通过，
    公告未发生则排除下界已经能确定通过的分配。两个方向同时覆盖未知的仙人限度。 -/
namespace Joint.ModuleSupport

variable {p q : Scope} {s : Panel} {t : Item} {a r : String}

private def bound (p : Scope) (s : Panel) (lower : Bool) (a role : String) :=
  if lower then p.certain s a role else p.possible s a role

private def excluded (p : Scope) (s : Panel) (lower : Bool) (a : String) :=
  if lower then p.possible s a "预言家" else p.certain s a "预言家"

private def scan (s : Panel) (a : String) (lower : Bool) (b : String) : Bool :=
  if b == "大人物" then
    if lower then s.zone b == s.zone a && s.territory == some (s.zone a)
    else s.zone b == s.zone a || s.territory.isNone || s.territory == some (s.zone a)
  else s.zone b == s.zone a

private def autoPass (p : Scope) (s : Panel) (t : Item) (a r : String) (lower : Bool) :=
  let possible := bound p s lower
  let detect := p.m == "MC" && s.meter == 0 && s.living.any fun b =>
    possible b "侦探" && scan s a lower b
  let watcher := 0 < s.count a "绝" && (s.atZone (s.zone a)).any (possible · "监视者")
  r == "强迫症" || t.key == "AHR.E6" || detect || watcher

private def bonus (p : Scope) (s : Panel) (_a r : String) (lower : Bool) :=
  p.plan.x.contains "MZ.R9" && r == "平民" && s.living.any (bound p s lower · "预言家")

private def need (t : Item) (a : String) (n : Nat) :=
  n + (if t.actual == "猎奇杀人" then (if a == "教主" then 2 else 1) else 0)

private def earned (p : Scope) (s : Panel) (t : Item) (a r : String) (lower : Bool) :=
  let easier := if ["前兆","送葬","冲动杀人"].contains t.actual then (if a == "教主" then 2 else 1) else 0
  p.score s a t.actual r + easier + (if bonus p s a r lower then 1 else 0)

private def threshold (p : Scope) (a : String) :=
  if a == "仙人" then optionNumber p.extras "limit" else limits.lookup a

private def banned (p : Scope) (s : Panel) (a : String) (lower : Bool) :=
  (lower && a == "手下") || (s.atZone (s.zone a)).any (fun b => b != a && excluded p s lower b)

private def reaches (p : Scope) (s : Panel) (t : Item) (a r : String) (lower : Bool) : Bool :=
  match threshold p a with
  | none => !lower
  | some n => decide (need t a n ≤ earned p s t a r lower)

private theorem pass_shape (p : Scope) (s : Panel) (t : Item) (a r : String) (lower : Bool) :
    p.pass s t a r lower = true ↔ s.live a = true ∧ banned p s a lower = false ∧
      (autoPass p s t a r lower = true ∨ reaches p s t a r lower = true) := by
  change (if !s.live a then false else if banned p s a lower then false
    else if autoPass p s t a r lower then true else reaches p s t a r lower) = true ↔ _
  cases s.live a <;> cases banned p s a lower <;> cases autoPass p s t a r lower <;> simp

private structure Direction (p q : Scope) (lower : Bool) : Prop where
  mode : p.m = q.m
  plan : p.plan = q.plan
  on : ∀ s a r, bound p s lower a r = true → bound q s lower a r = true
  off : ∀ s a, excluded q s lower a = true → excluded p s lower a = true
  limit : ∀ a, threshold p a = threshold q a ∨
    (if lower then threshold p a = none else threshold q a = none)

private theorem upper (h : Wider p q) : Direction p q false := by
  refine ⟨h.mode,h.plan,fun _ _ _ => h.possible,fun _ _ => h.certain,?_⟩
  intro a
  rcases h.extras with eq|eq
  · unfold threshold
    split
    · right; rw [eq]; rfl
    · exact Or.inl rfl
  · exact Or.inl (by simp only [threshold,eq])

private theorem lower (h : Wider p q) : Direction q p true := by
  refine ⟨h.mode.symm,h.plan.symm,fun _ _ _ => h.certain,fun _ _ => h.possible,?_⟩
  intro a
  rcases h.extras with eq|eq
  · unfold threshold
    split
    · right; rw [eq]; rfl
    · exact Or.inl rfl
  · exact Or.inl (by simp only [threshold,eq])

variable {k : Bool}
private theorem Direction.ban (h : Direction p q k) (yes : banned q s a k = true) :
    banned p s a k = true := by
  simp only [banned,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at yes ⊢
  rcases yes with yes|⟨b,mem,ne,yes⟩
  · exact Or.inl yes
  · exact Or.inr ⟨b,mem,ne,h.off _ _ yes⟩

private theorem Direction.force (h : Direction p q k) (yes : autoPass p s t a r k = true) :
    autoPass q s t a r k = true := by
  simp only [autoPass,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,h.mode] at yes ⊢
  rcases yes with ((easy|⟨hm,b,mem,yes,loc⟩)|⟨n,b,mem,yes⟩)
  · exact Or.inl (Or.inl easy)
  · exact Or.inl (Or.inr ⟨hm,b,mem,h.on _ _ _ yes,loc⟩)
  · exact Or.inr ⟨n,b,mem,h.on _ _ _ yes⟩

private theorem Direction.score (h : Direction p q k) (s : Panel) (t : Item) (a r : String) :
    earned p s t a r k ≤ earned q s t a r k := by
  have add : bonus p s a r k = true → bonus q s a r k = true := by
    simp only [bonus,h.plan,Bool.and_eq_true,List.any_eq_true]
    rintro ⟨hit,b,mem,yes⟩
    exact ⟨hit,b,mem,h.on _ _ _ yes⟩
  have same : p.score s a t.actual r = q.score s a t.actual r := by
    simp only [Scope.score,h.mode,h.plan]
  simp only [earned,same]
  apply Nat.add_le_add_left
  by_cases yes : bonus p s a r k = true
  · simp [yes,add yes]
  · simp [yes]

private theorem Direction.pass (h : Direction p q k) (yes : p.pass s t a r k = true) :
    q.pass s t a r k = true := by
  rw [pass_shape] at yes ⊢
  obtain ⟨live,notBan,go⟩ := yes
  refine ⟨live,Bool.eq_false_iff.mpr (fun x => (Bool.eq_false_iff.mp notBan) (h.ban x)),?_⟩
  apply Or.imp h.force _ go
  unfold reaches
  rcases h.limit a with same|missing
  · rw [same]
    cases threshold q a with
    | none => exact id
    | some n =>
      simp only [decide_eq_true_eq]
      exact fun enough => Nat.le_trans enough (h.score s t a r)
  · cases k <;> simp only [Bool.false_eq_true,↓reduceIte] at missing <;> simp [missing]

theorem Wider.upper_pass (h : Wider p q) (yes : p.pass s t a r false = true) :
    q.pass s t a r false = true := (upper h).pass yes

theorem Wider.lower_pass (h : Wider p q) (yes : q.pass s t a r true = true) :
    p.pass s t a r true = true := (lower h).pass yes

theorem Wider.pass_result (h : Wider p q) {reported : Bool} {r' : Slot}
    (yes : p.pass s t a (p.current s a r') (!reported) = reported) :
    q.pass s t a (q.current s a r') (!reported) = reported := by
  rw [← h.current]
  cases reported with
  | true => exact h.upper_pass yes
  | false =>
    apply Bool.eq_false_iff.mpr
    intro no
    have clash := h.lower_pass no
    exact Bool.noConfusion (yes.symm.trans clash)

theorem Wider.entry (h : Wider p q) {e : Section} (yes : entryOK p e t = true) :
    entryOK q e t = true := by
  unfold entryOK at yes ⊢
  cases crowd : t.crowd with
  | true => simpa only [crowd,↓reduceIte] using yes
  | false =>
    rw [crowd] at yes
    cases claim : e.announced with
    | true =>
      simp only [claim,Bool.false_eq_true,↓reduceIte,beq_iff_eq,List.any_eq_true] at yes ⊢
      obtain ⟨x,hx,r,hr,passed⟩ := yes
      exact ⟨x,hx,r,h.choices x hr,by rw [← h.current];exact h.upper_pass passed⟩
    | false =>
      simp only [claim,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at yes ⊢
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨x,hx,all⟩ := List.any_eq_true.mp bad
      apply (Bool.eq_false_iff.mp yes)
      refine List.any_eq_true.mpr ⟨x,hx,?_⟩
      apply List.all_eq_true.mpr
      intro r hr
      have y := List.all_eq_true.mp all r (h.choices x hr)
      rw [h.current]
      exact h.lower_pass y

end Joint.ModuleSupport
