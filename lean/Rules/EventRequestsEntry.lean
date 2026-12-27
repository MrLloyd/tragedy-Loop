import Rules.EventStockCheck
import Rules.EventKeyWritten

namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Source Agree
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace Issue

def slotPath : List Way := .right :: .left :: line
def trackPath := Way.each :: slotPath

def valid (d : Formula) :=
  d.key != "G5.生者" && d.key != Event.plans.key && d.key != Event.getActors.key &&
    d.key != Event.eligible.key &&
    match d.body with
    | .bind name raw rest => name == "参数列" && sameE rest fallbackBody && audit [] raw trackPath
    | _ => false

/-- 依据 G8 事件段实表核对各效应体，排除对生者公式和段选择器的名称遮蔽。 -/
theorem all_checked : scope.all valid = true := by decide +kernel

theorem suffix_link {xs} (ok : xs.all valid = true) : LiveLink (xs ++ following) := by
  induction xs with
  | nil => exact ⟨_,_,rfl,rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b,p,q,r⟩ := ih tail
    simp only [valid,Bool.and_eq_true,bne_iff_ne] at head
    refine ⟨a,b,?_,q,r⟩
    rw [List.cons_append,locate,if_neg (by simpa using head.1.1.1.1)]
    exact p

theorem inside {xs : List Formula} {k} (ok : xs.all valid = true) (key : k ∈ xs.map Formula.key) :
    ∃ d rest, locate k (xs ++ following) = some (d,rest) ∧ valid d = true ∧ LiveLink rest := by
  induction xs with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    by_cases found : d.key = k
    · exact ⟨_,_,by rw [List.cons_append,locate,if_pos (beq_iff_eq.mpr found)],head,suffix_link tail⟩
    · rw [List.map_cons,List.mem_cons] at key
      rw [List.cons_append,locate,if_neg (by simpa using found)]
      exact ih tail (key.resolve_left (Ne.symm found))

theorem recipe {k} (key : k ∈ scope.map Formula.key) :
    ∃ d rest, locate k stageLib = some (d,rest) ∧ valid d = true ∧ LiveLink rest := by
  have h := Issue.inside all_checked key
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp key
  have ed := List.all_eq_true.mp all_checked d mem
  simp only [valid,Bool.and_eq_true,bne_iff_ne] at ed
  unfold stageLib
  simp only [List.cons_append,List.nil_append,locate,beq_iff_eq,
    if_neg (Ne.symm ed.1.1.1.2),if_neg (Ne.symm ed.1.1.2),if_neg (Ne.symm ed.1.2)]
  exact h

theorem body_ok {d lib s env out} (link : LiveLink lib) (ready : Scope s.now)
    (ok : valid d = true) (run : eval lib s env d.body = .ok out) :
    InPath (Plain s.now) trackPath out := by
  have h := (Bool.and_eq_true_iff.mp ok).2
  split at h <;> try contradiction
  rename_i name raw rest body
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [body,h.1.1,sameE_eq h.1.2,eval.eq_7] at run
  obtain ⟨r,made,b⟩ := ok_bind run
  rw [fallbackBody] at b
  rcases Event.Bound.cond_result b with stop | active
  · exact audit_ok (e:=Event.skip) link ready (any_env _ _) (by decide +kernel) stop
  · rw [v,eval.eq_2] at active
    cases active
    exact audit_ok link ready (any_env _ _) h.2 made

theorem stage_ok {s env x out} (ready : Scope s.now)
    (ok : branches x = true) (run : eval stageLib s env x = .ok out) :
    InPath (Plain s.now) trackPath out := by
  induction x using branches.induct with
  | case1 _ a b ia ib =>
    rw [branches,Bool.and_eq_true] at ok
    rcases Event.Bound.cond_result run with yes | no
    · exact ia ok.1 yes
    · exact ib ok.2 no
  | case2 k name =>
    simp only [branches,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
    obtain ⟨d,rest,link,shape,live⟩ := recipe ok.2
    rw [eval.eq_9,link] at run
    obtain ⟨_,_,exec⟩ := ok_bind run
    exact body_ok live ready shape exec
  | case3 e _ =>
    have fallback : sameE e Event.skip = true := by
      rw [branches] at ok
      exact ok
      all_goals assumption
    rw [sameE_eq fallback] at run
    have link : LiveLink stageLib := ⟨_,_,rfl,rfl,rfl⟩
    exact audit_ok link ready (any_env _ _) (by decide +kernel) run

end Issue
end Rule.Ledger
