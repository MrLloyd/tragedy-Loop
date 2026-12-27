import Rules.EventStockTag
import Rules.ProgressEligible

/-! 逐项验算非护卫增加的目标与种类。所有绑定均考虑同名遮蔽。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Source
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

abbrev Context := List (String × Mark)
def LegalEnv (r : Row) (ctx : Context) (env : Row) :=
  ∀ n tag, ctx.lookup n = some tag → ∃ v, env.lookup n = some v ∧ ValidMark r tag v

theorem any_env (r : Row) (env : Row) : LegalEnv r [] env :=
  fun _ _ h => nomatch h
theorem LegalEnv.insert {r ctx env k a x} (h : LegalEnv r ctx env) (m : ValidMark r a x) :
    LegalEnv r ((k,a)::ctx) ((k,x)::env) := by
  intro n tag p
  by_cases same : n = k
  · subst n
    simp only [List.lookup_cons,beq_self_eq_true,Option.some.injEq] at p
    cases p
    exact ⟨x,by simp,m⟩
  · simp only [List.lookup_cons,show (n == k) = false from by simpa using same] at p ⊢
    exact h n tag p

theorem LegalEnv.get {r ctx env k tag lib s x} (h : LegalEnv r ctx env)
    (present : ctx.lookup k = some tag) (run : eval lib s env (.var k) = .ok x) :
    ValidMark r tag x := by
  obtain ⟨v,seen,ok⟩ := h _ _ present
  rw [eval.eq_2,seen] at run
  cases run
  exact ok

def checkKind (ctx : Context) : E → Bool
  | .lit a => plain a
  | .var k => decide (ctx.lookup k = some .kind)
  | .un .fst (.un .snd (.var k)) => decide (ctx.lookup k = some .rate)
  | _ => false

theorem checked_kind {lib s env ctx e out} (ok : LegalEnv s.now ctx env)
    (pass : checkKind ctx e = true) (run : eval lib s env e = .ok out) : plain out = true := by
  unfold checkKind at pass
  split at pass <;> try contradiction
  · rw [eval.eq_1] at run
    cases run
    exact pass
  · exact ok.get (of_decide_eq_true pass) run
  · rw [eval.eq_4] at run
    obtain ⟨x,t,u⟩ := ok_bind run
    rw [eval.eq_4] at t
    obtain ⟨y,m,step⟩ := ok_bind t
    have q := ok.get (of_decide_eq_true pass) m
    cases y <;> try contradiction
    cases step
    cases x <;> try contradiction
    cases u
    exact q

def cardArg : E → Option String
  | .fold _ _ _ _ (.cond (.bin .eq _ (.var n)) _ _) => some n
  | _ => none
def checkCard (ctx : Context) (e : E) :=
  match cardArg e with
  | some n => sameE e (fromCard (v n)) && independent "卡注入" (v n) &&
      decide (ctx.lookup n = some Mark.member)
  | none => false
def checkPlace (ctx : Context) : E → Bool
  | .lit a => site a
  | .var k => decide (ctx.lookup k = some .site)
  | x => checkCard ctx x
def Place (r : Row) (x : V) := x ∈ Invariant.entityPlaces r ∨ x ∈ Invariant.boards
theorem is_board {r x} (h : site x = true) : Place r x := by
  cases x <;> try contradiction
  simp only [site,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  exact .inr (List.mem_map.mpr ⟨_,h.2,by rw [h.1]⟩)

theorem checked_card {lib s env ctx e out} (ready : Scope s.now) (ok : LegalEnv s.now ctx env)
    (pass : checkCard ctx e = true) (run : eval lib s env e = .ok out) : Place s.now out := by
  unfold checkCard at pass
  split at pass <;> try contradiction
  rename_i n _
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨x,look,member⟩ := ok n _ pass.2
  obtain ⟨a,entry,rfl⟩ := ready.crew.listed x member
  have read : eval lib s env (v n) = .ok (.key "卡" a) := by rw [v,eval.eq_2,look];rfl
  rw [sameE_eq pass.1.1,card_value pass.1.2 read entry] at run
  cases run
  exact .inl (site_member member)

theorem checked_place {lib s env ctx e out} (ready : Scope s.now) (ok : LegalEnv s.now ctx env)
    (pass : checkPlace ctx e = true) (run : eval lib s env e = .ok out) : Place s.now out := by
  unfold checkPlace at pass
  split at pass
  · rw [eval.eq_1] at run
    cases run
    exact is_board pass
  · exact is_board (ok.get (of_decide_eq_true pass) run)
  · exact checked_card ready ok pass run

def Plain (r : Row) (x : V) := ∀ a k, x = V.pair a k → Place r a ∧ plain k = true
def line : List Agree.Way := [.each,.left]
def Certified (r : Row) := InPath (Plain r) line

theorem certified_row {r xs} (h : Certified r (cells xs)) (x) (m : x ∈ xs) :
    withinDomain (Invariant.entityPlaces r) x.1 ∧ x.1.2 ≠ "护" := by
  have q := h (row x) ⟨_,_,_,rfl,List.mem_map_of_mem m⟩ (code x.1) (.n x.2) rfl
    (.key "位置" x.1.1) (.key "种类" x.1.2) rfl
  simp only [Place,plain,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,Invariant.boards,
    List.mem_map,V.key.injEq,true_and,exists_eq_right] at q
  exact ⟨⟨q.2.1.2,q.1⟩,q.2.2⟩

theorem certified_requests {r b} (h : Certified r (cells b.plus)) :
    Requests (Invariant.entityPlaces r) b := by
  refine ⟨fun x m => (certified_row h x m).1,.inl ?_⟩
  intro z
  apply absent
  intro member
  obtain ⟨x,m,eq⟩ := List.mem_map.mp member
  exact (certified_row h x m).2 (congrArg Prod.snd eq)

end Rule.Ledger
