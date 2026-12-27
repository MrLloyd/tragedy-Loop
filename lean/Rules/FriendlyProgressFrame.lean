import Rules.FriendlyProgressNinja
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

def helpers := ["G7.可声明","G5.轮值","F1.C","G5.生者","G7.无视","G7.参数","F1.规则","F1.身份","F1.A"]
def inspected := ["activeUse","phase","y","roleMap","attached","meter","dead","loc","x","tokens",
  "friendUses","loop","day","m","calendar","territory","inLoop","zones","leader","roster"]
def safeTerm : E → Bool
  | .lit _ | .var _ => true
  | .field w k => w == .now && inspected.contains k
  | .un _ a => safeTerm a
  | .bin _ a b | .bind _ a b => safeTerm a && safeTerm b
  | .cond g a b | .fold _ _ g a b => safeTerm g && safeTerm a && safeTerm b
  | .call name x => helpers.contains name && safeTerm x

def safeDef (d : Formula) := !helpers.contains d.key || safeTerm d.body

def agree (s t : Snapshot) := ∀ k ∈ inspected, s.now.lookup k = t.now.lookup k
def sameCalls (lib : Library) (s t : Snapshot) :=
  ∀ k ∈ helpers, ∀ d ds, locate k lib = some (d,ds) → ∀ v,
    eval ds s [(d.arg,v)] d.body = eval ds t [(d.arg,v)] d.body

theorem sameEval {lib s t env e}
    (keep : agree s t) (calls : sameCalls lib s t) (safe : safeTerm e) :
    eval lib s env e = eval lib t env e := by
  induction e generalizing env with
  | lit v | var v => rw [eval,eval]
  | field w k =>
    simp [safeTerm] at safe
    rw [safe.1,eval,eval]
    simp only [readAt,keep k safe.2]
  | un op x ih =>
    rw [eval,eval,ih safe]
  | bin op x y ih jh =>
    simp only [safeTerm,Bool.and_eq_true] at safe
    rw [eval,eval,ih safe.1,jh safe.2]
  | cond g a b ih jh kh =>
    simp only [safeTerm,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih safe.1.1,jh safe.1.2,kh safe.2]
  | bind k x body ih jh =>
    simp only [safeTerm,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih safe.1,jh safe.2]
  | fold item key source start body ih jh kh =>
    simp only [safeTerm,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih safe.1.1,jh safe.1.2,kh safe.2]
  | call k x ih =>
    simp only [safeTerm,Bool.and_eq_true,List.contains_iff_mem] at safe
    rw [eval,eval,ih safe.2]
    apply congrArg
    funext v
    split <;> rename_i eq
    · exact calls k safe.1 _ _ eq v
    · rfl

theorem sameAll {lib : Library} {s t} (keep : agree s t) (checked : lib.all safeDef) :
    sameCalls lib s t := by
  induction lib with
  | nil => intro _ _ _ _ h; contradiction
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true] at checked
    obtain ⟨safe,tail⟩ := checked
    intro k m f fs found val
    rw [locate] at found
    split at found
    · rename_i eq
      cases found
      have hit : helpers.contains d.key = true := by simpa [beq_iff_eq.mp eq] using m
      exact sameEval keep (ih tail) (by unfold safeDef at safe; rw [hit] at safe; exact safe)
    · exact ih tail _ m _ _ found val

theorem safeHelpers : program.library.all safeDef := by decide +kernel
theorem safeVisible : safeTerm visibleMenu := by decide +kernel
theorem safePublish : safeTerm publishMenu := by decide +kernel
theorem safeTail : safeTerm otherwiseDone := by decide +kernel

end Rule.Friendly.Evidence
