import Protagonist.ModuleEventDirectory

/-! 真实 F4 实物格与正向稀疏表排列相同。AI 的计分遍历每个种类的
    实体数量，不将同一格多枚筹码折为一枚。 -/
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

theorem counters_perm {xs : List Ledger.Count} {places : List V}
    (good : Ledger.Good places xs) (sync : Supplies w p)
    (get : w.lookup "tokens" = some (Ledger.cells xs)) : xs.Perm p.counters := by
  have once {α : Type} [DecidableEq α] (x : α) {ls : List α} (nd : ls.Nodup) :
      ls.count x = if x ∈ ls then 1 else 0 := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      rw [List.nodup_cons] at nd
      by_cases e : a = x
      · subst a; simp [List.count_cons,List.count_eq_zero_of_not_mem nd.1]
      · simp [List.count_cons,e,Ne.symm e,ih nd.2]
  apply List.perm_iff_count.mpr
  rintro ⟨⟨b,k⟩,n⟩
  rw [once _ (no_dupes _ good.single),once _ (no_dupes _ sync.positive.1.single)]
  have same : ((b,k),n) ∈ xs ↔ ((b,k),n) ∈ p.counters := by
    rw [sync.at_token _ _ _ get]
    constructor
    · intro mem
      exact ⟨(good.domain _ mem).2.1,measure_of_mem good.single mem⟩
    · rintro ⟨pos,amount⟩
      have occurs : (b,k) ∈ xs.map Prod.fst := by
        apply Classical.byContradiction
        intro absent
        rw [Ledger.absent absent] at amount
        omega
      obtain ⟨⟨c,v⟩,mem,same⟩ := List.mem_map.mp occurs
      change c = _ at same
      subst c
      rw [measure_of_mem good.single mem] at amount
      exact amount ▸ mem
  by_cases h : ((b,k),n) ∈ p.counters
  · rw [if_pos (same.mpr h),if_pos h]
  · rw [if_neg (mt same.mp h),if_neg h]

def contender := (v "候选").first
def facing := (v "候选").second
def trial (a : String) (z : V) : Row := [("候选",V.pair (.key "卡" a) z)]

theorem candidate_key {lib} : eval lib snap (trial x z) contender = .ok (.key "卡" x) := by
  rw [contender,E.first,v,eval.eq_4,eval.eq_2];rfl

def physical_step :=
  let a := v "实格"
  E.cond (a.first.first.eq (fromCard contender)) (.bin .add (v "枚数") a.second) (v "枚数")

theorem physical_one {lib} (valid : x ∈ characterNames) (cell : Ledger.Count) (n : Nat) :
    eval lib snap (("实格",Ledger.row cell)::("枚数",.n n)::trial x z) physical_step =
      .ok (.n (if cell.1.1 == x then n + cell.2 else n)) := by
  let ctx := ("实格",Ledger.row cell)::("枚数",V.n n)::trial x z
  have site : eval lib snap ctx (v "实格").first.first = .ok (.key "位置" cell.1.1) := by
    simp only [E.first,v,eval.eq_4,eval.eq_2];rfl
  have arg : eval lib snap ctx contender = .ok (.key "卡" x) := by
    rw [contender,E.first,v,eval.eq_4,eval.eq_2];rfl
  have same : eval lib snap ctx ((v "实格").first.first.eq (fromCard contender)) =
      .ok (.b (cell.1.1 == x)) := by
    rw [E.eq,Death.eval_at_bin _ site (Ledger.card_value (by decide) arg valid)]
    simp only [Binary.apply,Death.key_test]
  rw [physical_step,Death.eval_cond same]
  split <;> simp only [v,E.second,eval.eq_5,eval.eq_4,eval.eq_2] <;> rfl

theorem physical_list {lib} (valid : x ∈ characterNames) (xs : List Ledger.Count) (n : Nat) :
    (xs.map Ledger.row).foldlM (fun acc cell =>
        eval lib snap (("实格",cell)::("枚数",acc)::trial x z) physical_step) (.n n) =
      .ok (.n (n + ((xs.filter (·.1.1 == x)).map Prod.snd).sum)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.foldlM_cons,physical_one valid]
    simp only [Bind.bind,Except.bind,ih,List.filter_cons]
    split <;> simp [Nat.add_assoc]

theorem physical {lib} (b : Board r g d w p snap) (valid : x ∈ characterNames) :
    eval lib snap (trial x z) (Dusk.totalPhysical contender) = .ok (.n (p.physical x)) := by
  obtain ⟨xs,read,good⟩ := b.stock
  have perm := counters_perm good b.sync read
  have zero : eval lib snap (trial x z) (E.n 0) = .ok (.n 0) := by rw [E.n,eval.eq_1];rfl
  rw [Dusk.totalPhysical,Death.eval_at_fold (field_now (b.funds.trans read)) zero,Panel.physical,
    ← sum_perm ((perm.filter (·.1.1 == x)).map Prod.snd)]
  simpa only [Nat.zero_add] using physical_list (lib:=lib) (snap:=snap) (z:=z) valid xs 0

end Joint.ModuleSupport.Origin
