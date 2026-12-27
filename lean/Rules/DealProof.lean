import Rules.Deal
import Space.Binding
namespace Rule.Deal
open Rule.Space

theorem distinct_lower {α : Type} [DecidableEq α] {xs ys : List α} (hx : xs.Nodup)
    (h : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x tail ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp hx
    have hx := h (List.mem_cons_self ..)
    have sub : tail ⊆ ys.erase x := by
      intro b hb
      have hne : b ≠ x := by intro e; subst b; exact nx hb
      exact (List.mem_erase_of_ne hne).mpr (h (List.mem_cons_of_mem _ hb))
    have lt := ih nd sub
    rw [List.length_erase_of_mem hx] at lt
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem unoccupied_lower {α : Type} [DecidableEq α] (boards busy : List α)
    (h : boards.Nodup) :
    boards.length ≤ (boards.filter (fun x => !busy.contains x)).length + busy.length := by
  have sub : boards.filter busy.contains ⊆ busy := by
    intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have bound := distinct_lower (h.sublist List.filter_sublist) sub
  have eq := (List.filter_append_perm busy.contains boards).length_eq
  rw [List.length_append] at eq
  omega

def boardValues := boardNames.map (V.key "位置")
def reusable (p : String) (isAuthor : Bool) :=
  (if isAuthor then ["竖向移动","不安+1","横向移动"] else ["禁止密谋"]).map
    fun name => V.pair (.key "席" p) (.pair (.key "牌" name) (.n 1))

theorem distinct_reusable (p : String) (j : Bool) : (reusable p j).Nodup := by
  cases j <;> simp [reusable]

/-- 已占只包含主人公的暗置。对 J 取空，对 H 只有此前的 0、1、2 个落点。
    显式证据是普通牌实例与余下版图的包含关系，不假设基数或生成成功。 -/
theorem domain_progress (p : String) (j key : Bool) (hand targets occupied : List V)
    (cards : reusable p j ⊆ hand) (prior : occupied.length ≤ if j then 0 else 2)
    (unblocked : boardValues.filter (fun x => !occupied.contains x) ⊆ targets) :
    let n := if j && !key then 3 else 1
    n ≤ (uniq hand).length ∧ n ≤ (uniq targets).length ∧
      0 < ((Domain.choose n hand).cross (.inject n targets)).card := by
  let n := if j && !key then 3 else 1
  have lowerH := distinct_lower (distinct_reusable p j)
    (ys := uniq hand) (by intro x hx; exact (mem_uniq ..).mpr (cards hx))
  have hbN : boardValues.Nodup := by simp [boardValues,boardNames]
  have lowerB := unoccupied_lower boardValues occupied hbN
  have lowerT := distinct_lower (hbN.sublist List.filter_sublist)
    (ys := uniq targets) (by intro x hx; exact (mem_uniq ..).mpr (unblocked hx))
  have hb : boardValues.length = 4 := rfl
  have hc : n ≤ (uniq hand).length := by
    cases j <;> cases key <;> simp [n,reusable] at * <;> omega
  have ht : n ≤ (uniq targets).length := by
    cases j
    · change occupied.length ≤ 2 at prior
      change 1 ≤ _
      omega
    · change occupied.length ≤ 0 at prior
      cases key <;> simp [n] <;> omega
  refine ⟨hc,ht,?_⟩
  have w := Domain.placement n (uniq hand) (uniq targets) (nodup_uniq _) (nodup_uniq _) hc ht
  have good := Domain.nonempty_iff _ |>.mp ⟨_,w⟩
  simpa only [Domain.card,uniq_eq (nodup_uniq _)] using good

def handValue : V := .pair (.key "牌区" "手中") (.null placeT)

/-- 对实际回收表达求值。即使盘面有单希，明牌中非希望且不受轮限者必须回手。 -/
theorem reusable_returns (s : Snapshot) (env : Row) (lib : Library)
    (one once hope visible old : E) (k : Bool)
    (oneValue : eval lib s env one = .ok (.b k))
    (ordinary : eval lib s env once = .ok (.b false))
    (notHope : eval lib s env hope = .ok (.b false))
    (played : eval lib s env visible = .ok (.b true)) :
    eval lib s env (recovery one once hope visible old) = .ok handValue := by
  cases k <;> simp [recovery,Casting.both,eval.eq_1,eval.eq_5,eval.eq_6,oneValue,ordinary,notHope,played,
    vacant,zone,E.pair,E.b,E.key,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,handValue]

theorem unused_kept (s : Snapshot) (env : Row) (lib : Library)
    (one once hope visible old : E) (k : Bool)
    (oneValue : eval lib s env one = .ok (.b k))
    (notHope : eval lib s env hope = .ok (.b false))
    (unused : eval lib s env visible = .ok (.b false)) :
    eval lib s env (recovery one once hope visible old) = eval lib s env old := by
  cases k <;> simp [recovery,Casting.both,eval.eq_1,eval.eq_6,oneValue,notHope,unused,E.b,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

end Rule.Deal
