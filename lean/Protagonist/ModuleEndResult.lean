import Protagonist.ModuleEndArea

/-! 将正式轮末判据对应到传播器实际读取的 publicLoss / individualLoss。
    仅在同一分配的全部角色轴上取 "0"，未发生身份命中时保留公开分支。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

variable {c : Context} {k : String}

def Matches (u : State) (c : Context) (r : Seed) (g : Input) (d : Digits) (e : Section) (k : String) :=
  let p := exactScope r g d
  (sideLoss g e.start.post = true ∨ RuleHit u k ∨ Selected (anyGone p e.start.post)) ↔
    (publicLoss c p e k = true ∨ Selected (individualLoss c p e.start.post k))

theorem chosen_append (xs ys : List Test) :
    Selected (xs ++ ys) ↔ Selected xs ∨ Selected ys := by
  simp only [Selected,List.mem_append,or_and_right,exists_or]

theorem match_public {b : Bool}
    (pub : publicLoss c (exactScope r g d) e k = (sideLoss g e.start.post || b))
    (indiv : individualLoss c (exactScope r g d) e.start.post k = anyGone (exactScope r g d) e.start.post ++ [])
    (hit : RuleHit u k ↔ b = true) : Matches u c r g d e k := by
  simp only [Matches,pub,indiv,List.append_nil,hit,Bool.or_eq_true,or_assoc]

theorem match_definite {condition : Prop} [Decidable condition]
    (hit : RuleHit u k ↔ condition)
    (pub : publicLoss c (exactScope r g d) e k = (sideLoss g e.start.post || decide condition))
    (indiv : individualLoss c (exactScope r g d) e.start.post k = anyGone (exactScope r g d) e.start.post ++ []) :
    Matches u c r g d e k :=
  match_public pub indiv (hit.trans decide_eq_true_iff.symm)

theorem match_roles {tests : List Test}
    (hit : RuleHit u k ↔ Selected tests)
    (pub : publicLoss c (exactScope r g d) e k = (sideLoss g e.start.post || false))
    (indiv : individualLoss c (exactScope r g d) e.start.post k = anyGone (exactScope r g d) e.start.post ++ tests) :
    Matches u c r g d e k := by
  simp only [Matches,pub,indiv,chosen_append,hit,Bool.or_false]
  rw [@or_comm (Selected tests)]

def scalarRules := ["MC.R1","MC.R2","MC.R5","WM.R1","WM.R3","WM.R4","AHR.R4","AHR.R5",
  "BTX.R4","BTX+.R4","MZ.R4","BTX.R1","BTX+.R1","LL.R1","MZ.R2"]

theorem AtEnd.scalar (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (mem : k ∈ scalarRules) : Matches u c r g d e k := by
  simp only [scalarRules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact match_definite (h.mc1 dec init) rfl rfl
  · exact match_definite (h.mc2 dec init) rfl rfl
  · exact match_definite (h.mc5 dec init) rfl rfl
  · exact match_definite (h.wm1 dec init) rfl rfl
  · exact match_definite (h.wm3 dec init) rfl rfl
  · exact match_definite (h.wm4 dec init) rfl rfl
  · refine match_public (b:=e.start.post.meter % 2 == 0) rfl rfl ?_
    rw [beq_iff_eq];exact h.ahr4 dec init
  · let n := (e.start.post.dead.filter (e.start.post.zone · != "移除")).length
    refine match_public (b:=e.start.post.cycle ≤ n || 3 ≤ n) rfl rfl ?_
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact h.ahr5 dec init
  · exact match_definite (h.shrine dec init (.inl rfl)) rfl rfl
  · exact match_definite (h.shrine dec init (.inr (.inl rfl))) rfl rfl
  · exact match_definite (h.shrine dec init (.inr (.inr rfl))) rfl rfl
  · exact match_roles (h.key_people dec init (.inl rfl)) rfl rfl
  · exact match_roles (h.key_people dec init (.inr (.inl rfl))) rfl rfl
  · exact match_roles (h.key_people dec init (.inr (.inr rfl))) rfl rfl
  · exact match_roles (h.ninja dec init) rfl rfl

def noMain := (sideKeys true).filter (fun k => (picked k (gates judged)).isEmpty)

theorem blank_main (mem : k ∈ noMain) : Matches u c r g d e k := by
  have skip : testsFor k = [] := by
    rw [literals]
    exact List.isEmpty_iff.mp (List.mem_filter.mp mem).2
  have empty : RuleHit u k ↔ false = true := by simp [hit_none skip]
  have shapes : noMain = ["FS.R3","BTX.R5","BTX+.R5","MZ.R1","MZ.R5","MC.R3","MC.R4",
      "HSA.R1","HSA.R2","HSA.R3","HSA.R4","HSA.R5","AHR.R2","LL.R2","LL.R5"] := by decide +kernel
  rw [shapes] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact match_public rfl rfl empty

def priorRules := ["BTX.R2","BTX+.R2","WM.R2","LL.R3","BTX.R3","BTX+.R3",
  "MZ.R3","WM.R5","AHR.R1","LL.R4","AHR.R3"]

theorem AtEnd.current_cases (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (mem : k ∈ sideKeys true) (nonFS : k ∉ ["FS.R1","FS.R2"]) (current : k ∉ priorRules) :
    Matches u c r g d e k := by
  have split : (sideKeys true).all (fun y =>
    ((["FS.R1","FS.R2"] ++ priorRules) ++ (noMain ++ scalarRules)).contains y) = true := by decide +kernel
  have cases := List.contains_iff_mem.mp (List.all_eq_true.mp split _ mem)
  rcases List.mem_append.mp cases with other|ok
  · exact False.elim ((List.mem_append.mp other).elim nonFS current)
  · exact (List.mem_append.mp ok).elim blank_main (h.scalar dec init)

end Joint.ModuleSupport.Delta
