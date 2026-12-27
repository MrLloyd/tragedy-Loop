import Space.CostProof
import Space.Completion
namespace Rule.Space.Cost
open Rule.Control

theorem repeated {α : Type} {s : Shape} {bound : Nat}
    {xs : List α} {jobs : α → List Work} (limit : xs.length ≤ bound)
    (item : ∀ x ∈ xs, Produces s (jobs x)) :
    Produces (.repeatUpTo bound s) (xs.flatMap jobs) := by
  induction xs generalizing bound with
  | nil => exact .nil
  | cons x xs ih =>
    cases bound with
    | zero => simp at limit
    | succ n =>
      rw [List.flatMap_cons]
      exact .cons (item x (by simp))
        (ih (by simpa using limit) (fun a ha => item a (by simp [ha])))

def signalJobs (s : Signal κ Row) : List Work := [.run ⟨toString s.job.pc,s.job.env⟩]
def delayJobs (d : Ticket Row) : List Work := [.run ⟨toString d.job.pc,d.job.env⟩]

theorem collect_count {κ α : Type} [DecidableEq κ] {b q : Registry κ α} {ss out}
    (e : b.collect ss = some (out,q)) : out.length ≤ ss.length := by
  induction ss generalizing b out with
  | nil => cases e; exact Nat.le_refl _
  | cons a ss ih =>
    cases ha : b.register a with
    | none => simp [Registry.collect,ha] at e
    | some pair =>
      obtain ⟨xs,r⟩ := pair
      cases hs : r.collect ss with
      | none => simp [Registry.collect,ha,hs] at e
      | some pair =>
        obtain ⟨ys,t⟩ := pair
        simp only [Registry.collect,ha,hs,Option.bind_eq_bind,Option.bind,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        have more := ih hs
        have one : xs.length ≤ 1 := by
          unfold Registry.register at ha
          split at ha
          · contradiction
          split at ha <;> cases ha <;> simp
        simp only [List.length_append,List.length_cons]
        omega

/-- 按登记前的候选数预留，单个触发也在归纳范围内。 -/
theorem triggers {κ : Type} [DecidableEq κ] {b q : Registry κ Row} {ss out}
    {s : Shape} {bound : Nat} (e : b.collect ss = some (out,q))
    (limit : ss.length ≤ bound) (item : ∀ x ∈ ss, Produces s (signalJobs x)) :
    Produces (.repeatUpTo bound s) (out.flatMap signalJobs) :=
  repeated (Nat.le_trans (collect_count e) limit)
    (fun x hx => item x (Registry.collect_subset e hx))

theorem due_tasks {κ : Type} (b : Registry κ Row) {s : Shape}
    (item : ∀ x ∈ b.agenda, Produces s (delayJobs x)) :
    Produces (.repeatUpTo b.agenda.length s) (b.takeDue.1.flatMap delayJobs) := by
  have eq := (Registry.due_conservation b).length_eq
  rw [List.length_append] at eq
  exact repeated (by omega) (fun x hx => item x (((Registry.due_iff b x).mp hx).1))

/-- 消费批前登记的预算后，尚未到期的部分仍有余量。 -/
theorem due_cost {κ : Type} (t : Table) (b : Registry κ Row) {s : Shape}
    (item : ∀ x ∈ b.agenda, Produces s (delayJobs x)) :
    stackCost t (b.takeDue.1.flatMap delayJobs) + b.takeDue.2.agenda.length * s.cost t ≤
      b.agenda.length * s.cost t := by
  have eq := (Registry.due_conservation b).length_eq
  rw [List.length_append] at eq
  have done := repeated (Nat.le_refl b.takeDue.1.length)
    (jobs := delayJobs) (s := s) (fun x hx => item x (((Registry.due_iff b x).mp hx).1))
  rw [← eq,Nat.add_mul]
  exact Nat.add_le_add_right (produced_bound t done) _

end Rule.Space.Cost
