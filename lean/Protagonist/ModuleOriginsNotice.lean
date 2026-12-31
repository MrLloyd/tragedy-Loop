import Protagonist.ModuleOriginsEvent
import Protagonist.ModuleOriginsStart

/-! 逐条还原通知对应的面、日期与卡数。复制目标与被复制者读取同一轴时，
    配对行仍以各自的读面条件比较。未分配的附加面不从其它通知借用。 -/
namespace Joint.ModuleSupport.Origins
open Rule CastStage SlotRelation Support

def CoverOK (p : Scope) : Prop :=
  match p.target with
  | none => True
  | some a => At p a fun r => r.front == "平民" && r.back.isNone

def PlacementOK (c : Context) (p : Scope) (r : Read) : Prop :=
  if r.prior.phase != "2" || r.msg.1 != "盘面" then True else
  let b := r.prior
  let hidden := (panelRows r.msg.2).filterMap fun
    | ["放置","J",a,"=","背"] => some a
    | _ => none
  let due := p.m == "LL" && b.cycle ≤ 2 && c.notifications.any fun t =>
    t.index < r.index && t.kind == "揭示" && t.msg.2[1]? == some "密钥" &&
    t.prior.cycle == b.cycle && t.prior.day + 1 == b.day
  (hidden.length == (if due then 1 else 3)) = true ∧
    ∀ a ∈ hidden.filter Rule.Deal.characterNames.contains, At p a fun base =>
      !["狼人","预言家"].contains (p.dealt b a base)

def IdentityOK (c : Context) (p : Scope) (d : Digits) (r : Read) : Prop :=
  let s := r.prior
  match r.msg with
  | ("揭示",[a,name]) =>
    if Rule.Deal.characterNames.contains a then
      let before := c.disclosure p.m p.plan.x r a
      At p a (fun slot => reveals p before a name (p.current before a slot))
    else (p.m == "HSA" && name == (if p.plan.y == "HSA.R1" then "丧尸" else "平民")) = true
  | ("拒绝",[a]) =>
    At p a fun x => (p.ignores s a (p.current s a x)).1 && !["局外人","模仿犯","护士"].contains a
  | ("友好声明",a :: k :: _) =>
    if s.phase == "5" && (!p.names.contains "妹妹" || a == "妹妹") then
      At p a fun x =>
        let flags := p.ignores s a (p.current s a x)
        let own := k == "1" && ((a == "医生" && 2 ≤ s.friendly a) || (a == "上位存在" && 1 ≤ s.friendly a))
        flags.2.2 || (flags.1 && own)
    else True
  | ("同身份",xs) =>
    ∀ a ∈ s.living.erase "模仿犯", ∃ u w,
      (p.options "模仿犯").head? = some u ∧ (p.options a).head? = some w ∧
        (p.current s "模仿犯" u == p.current s a w) = xs.contains a
  | ("公开X",[title]) =>
    (p.plan.x.any fun k => titleOf p.m k == some title) = true
  | ("X",[title]) =>
    (p.m == "WM" && p.plan.x.head?.bind (titleOf p.m) == some title) = true
  | ("当事人",[day,a]) =>
    match day.toNat? with
    | none => True
    | some n =>
      match c.header.calendar.lookup n with
      | none => True
      | some (title,_) => ∃ note key, d.ordered.lookup n = some (title,note,key,a)
  | _ => True

variable {c : Context} {p : Scope} {r : Read} {σ : Value} {s : Seed} {g : Input} {d : Digits}

theorem at_given (ρ : Value) (key : String) (p : Scope) (a : String) (f : Slot → Bool) :
    Allows (exactValue ρ) ((p.slot a f).require key) ↔ At p a f := by
  rw [test_allows]
  exact at_read _ _ _ _

theorem cover (p : Scope) : Check σ p.cover (CoverOK p) := by
  unfold Scope.cover CoverOK
  cases p.target with
  | none => exact .nil
  | some a => exact .of_iff (fun ρ => by simp only [holds_one,at_given])

theorem placement (c : Context) (p : Scope) (r : Read) :
    Check σ (placementRows c p r) (PlacementOK c p r) := by
  unfold placementRows PlacementOK
  exact .cases (fun _ => .nil) (fun _ =>
    .guarded (.of_iff (fun ρ => by simp only [holds_map,at_given];rfl)))

theorem at_pair (ρ : Value) (p : Scope) (a b : String) (f : Slot → Slot → Bool) :
    (exactValue ρ (p.axis a).1 ∈ (p.axis a).2 ∧ exactValue ρ (p.axis b).1 ∈ (p.axis b).2 ∧
      ((p.read a (exactValue ρ (p.axis a).1)).any fun u =>
        (p.read b (exactValue ρ (p.axis b).1)).any fun v => f u v) = true) ↔
      ∃ u v, (p.options a).head? = some u ∧ (p.options b).head? = some v ∧ f u v = true := by
  rw [read_head,read_head]
  cases left : (p.options a).head? with
  | none => simp
  | some x =>
    cases right : (p.options b).head? with
    | none => simp
    | some y =>
      have one := face_in ρ (p := p) (a := a) (by intro no; simp [no] at left)
      have two := face_in ρ (p := p) (a := b) (by intro no; simp [no] at right)
      simp [one,two]

theorem identity (c : Context) (d : Digits) (r : Read) (dates : ∀ n title note,
    c.header.calendar.lookup n = some (title,note) → Scheduled d n title) :
    Check σ (identityRows c (exactScope s g d) r) (IdentityOK c (exactScope s g d) d r) := by
  simp only [identityRows,IdentityOK]
  generalize r.msg = m
  split
  · exact .cases (fun _ => .of_iff (fun ρ => by simp only [holds_one,at_role])) (fun _ => .guard)
  · exact .of_iff (fun ρ => by simp only [holds_one,at_role])
  · exact .cases (fun _ => .of_iff (fun ρ => by simp only [holds_one,at_role])) (fun _ => .nil)
  · apply Check.of_iff
    intro ρ
    simp only [holds_map,pair_allows]
    refine forall_congr' (fun a => forall_congr' (fun _ => ?_))
    rw [at_pair]
    simp only [beq_iff_eq]
  · exact .guard
  · exact .guard
  · rename_i day a
    change Check σ _ (match day.toNat? with
      | none => True
      | some n =>
        match c.header.calendar.lookup n with
        | none => True
        | some (title,_) => ∃ note key, d.ordered.lookup n = some (title,note,key,a))
    cases day.toNat? with
    | none => exact .nil
    | some n =>
      dsimp only
      cases found : c.header.calendar.lookup n with
      | none => exact .nil
      | some row =>
        obtain ⟨title,note⟩ := row
        dsimp only
        obtain ⟨desc,k,a,hit⟩ := dates _ _ _ found
        have item : items (exactScope s g d) n title = [⟨k,a⟩] := by
          simp [items,exactScope,fromAddress,hit]
        apply Check.of_iff
        intro ρ
        rw [holds_one,allows_unary,item]
        have zero : exactValue ρ (dayAxis n [⟨k,a⟩]).1 ∈ (dayAxis n [⟨k,a⟩]).2 :=
          number_index (i := 0) (n := 1) (by decide)
        have read : readItem [⟨k,a⟩] (exactValue ρ (dayAxis n [⟨k,a⟩]).1) = some ⟨k,a⟩ := by
          rw [readItem,dayAxis]
          dsimp only
          rw [exact_day,decimal_index];rfl
        simp [read,zero,hit]
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇
    split
    · exact False.elim (h₁ _ _ rfl)
    · exact False.elim (h₂ _ rfl)
    · exact False.elim (h₃ _ _ _ rfl)
    · exact False.elim (h₄ _ rfl)
    · exact False.elim (h₅ _ rfl)
    · exact False.elim (h₆ _ rfl)
    · exact False.elim (h₇ _ _ rfl)
    · exact .nil

end Joint.ModuleSupport.Origins
