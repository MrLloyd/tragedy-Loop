import Proof.Permutation
namespace Forward

def State.withBatch (s : State) (f : Frozen) : State :=
  {s with now := {s.now with pc := .active,stack := .submit f :: s.now.stack}}

theorem step_batch_perm (s : State) (f : Frozen)
    {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    let a := s.withBatch f
    let b := s.withBatch {f with requests := rs,moves := ms}
    enabled a = enabled b ∧
    ∀ l, step a l = step b l ∧
      ∀ seat n, (step a l).map (observe · seat n) = (step b l).map (observe · seat n) := by
  let g := {f with requests := rs,moves := ms}
  have e : instruction (s.withBatch f) = instruction (s.withBatch g) :=
    congrArg (Except.map Live.instruction) (submit_instruction_perm {s.now with pc := .active} s f hr hm)
  refine ⟨congrArg (Except.map Instruction.labels) e,?_⟩
  intro l
  have v : step (s.withBatch f) l = step (s.withBatch g) l := by
    unfold step
    rw [e]
    rfl
  exact ⟨v,fun seat n => congrArg (Except.map (observe · seat n)) v⟩

theorem observe_prefix (s : State) (seat : String) (hi : seat ∈ allSeats)
    (n : Nat) (hn : n ≤ s.log.length) :
    observe s seat n = some (firstView s.config seat,
      (s.log.take n).flatMap fun e => (e.messages.filter (fun m => seat ∈ m.audience)).map
        fun m => (m.kind,m.args)) := by
  have visible (ms : List Message) : project seat ms =
      (ms.filter (fun m => seat ∈ m.audience)).map fun m => (m.kind,m.args) := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [project,List.contains_iff_mem] at *
      by_cases h : seat ∈ m.audience <;> simp [h,ih]
  simp [observe,hi,hn,visible]

theorem observe_after_step {s t : State} {l : Label} (edge : step s l = .ok t)
    (seat : String) (hi : seat ∈ allSeats) :
    ∃ ms, t.log = s.log ++ [⟨l,ms,t.now⟩] ∧
      (∀ n ≤ s.log.length, observe t seat n = observe s seat n) ∧
      observe t seat t.log.length = some (firstView s.config seat,
        (s.log.flatMap fun e => project seat e.messages) ++ project seat ms) := by
  obtain ⟨d,rfl⟩ := step_shape edge
  refine ⟨d.2,rfl,fun n hn => past_observe s seat l d n hn,?_⟩
  have len : (appendEdge s l d).log.length = s.log.length + 1 := by simp [appendEdge]
  rw [len,step_observe s seat hi]

theorem distribute_private (p : Core) (o : LetterOrder) (i : Hero) :
    project "J" (distribute p o).2 = [] ∧
    project (toString i.val) (distribute p o).2 = [("字母",[(o.letters[i.val]?).getD ""])] := by
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases cases3 with rfl|rfl|rfl <;> cases o <;> exact ⟨rfl,rfl⟩

theorem placed_private (zs : List String) (p : Core) (owner : Seat) (n : Nat) (v : Value)
    (seat : String) (other : seat ≠ owner.name) :
    project seat (placed zs p owner n v).2 = [] := by
  simp [project,placed,other]

theorem backstage_private (c : Config) (f : Frozen) (seat : String) (h : seat ≠ "J") :
    project seat (f.backstage c) = [] := by
  unfold Frozen.backstage
  split
  · rfl
  · dsimp only
    split <;> simp [project,h]

theorem declaration_view (c : Config) (p : Core) (who a i z later : String) (args : List String)
    (inner : Bool) (seat : String) (other : seat ≠ who) (valid : seat ∈ allSeats) :
    project seat (declareUse c p who (a::i::z::later::args) inner).2 =
      [("友好声明",a::i::publicTargets c a i later args)] := by
  simp [declareUse,project,announce,other,valid]

theorem identity_private (c : Config) (p q : Core) (seat : String) (other : seat ≠ "J")
    (valid : seat ∈ allSeats) :
    project seat (differences c p q) =
      (if (panelDelta (panel c p) (panel c q)).isEmpty then [] else
        [("盘面",(panelDelta (panel c p) (panel c q)).flatMap (· ++ [";"]))]) := by
  unfold differences
  dsimp only
  rw [project_append]
  split <;> split <;> simp [project,announce,other,valid]

end Forward
