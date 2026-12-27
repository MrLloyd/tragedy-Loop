import Proof.Transition
namespace Forward

theorem nonterminal_labels (i : Instruction) (h : i ≠ .terminal) : ∃ l, l ∈ i.labels := by
  cases i with
  | terminal => contradiction
  | auto => exact ⟨.auto,by simp [Instruction.labels]⟩
  | draw => exact ⟨.draw .ABC,by simp [Instruction.labels,orders]⟩
  | pick g first rest run => exact ⟨.pick g first,by simp [Instruction.labels]⟩
  | grid g hands positions valid run =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ valid.1
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ valid.2
    exact ⟨.pick g (.play x y),List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩
  | power g k alphabet n valid run =>
    rcases valid with rfl | nonempty
    · exact ⟨.pick g (.choice k []),by simp [Instruction.labels,guesses]⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    have e : List.replicate n x ∈ guesses alphabet n := by
      simp [guesses_iff]
      exact fun _ => hx
    exact ⟨_,List.mem_map.mpr ⟨_,e,rfl⟩⟩

theorem generated_progress (s : State) (i : Instruction) (h : instruction s = .ok i)
    (ne : i ≠ .terminal) : ∃ l t, step s l = .ok t := by
  obtain ⟨l,hl⟩ := nonterminal_labels i ne
  exact ⟨l,(allowed_iff s l).mp ⟨i.labels,by simp [enabled,h,Except.map],hl⟩⟩

def stackWeight (opening : Bool) (fs : List Frame) := (fs.map (Frame.weight opening)).sum

theorem resume_decreases (o cut : Bool) (f : Frozen) :
    stackWeight o (Frame.resume cut (.resumeAt f)).1 < Frame.weight o (.resumeAt f) := by
  cases cut
  · cases h : f.remaining <;> simp [Frame.resume,Frame.weight,stackWeight,Frozen.pending,h,Function.comp_def]
  · simp [Frame.resume,Frame.weight,stackWeight]

theorem tail_decreases (o cut : Bool) (f : Frozen) :
    stackWeight o (Frame.resume cut (.tail f)).1 < Frame.weight o (.tail f) := by
  cases h : f.remaining <;> cases k : f.completion <;>
    simp [Frame.resume,Frame.weight,stackWeight,Frozen.pending,h,k] <;> omega

theorem completed_decreases (o cut : Bool) (f : Frozen) :
    stackWeight o (Frame.resume cut (.completed f)).1 < Frame.weight o (.completed f) := by
  have eq (js : List Completion) :
      stackWeight o (js.map (fun j => Frame.run (.post j))) = 14 * js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have e : Frame.weight o (.run (.post j)) = 14 := rfl
      unfold stackWeight at *
      simp only [List.map_cons,List.sum_cons,e,ih,List.length_cons]
      omega
  simp only [Frame.resume,eq,Frame.weight,Nat.lt_succ_self]

end Forward
