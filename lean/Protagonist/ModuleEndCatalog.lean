import Protagonist.ModuleEndHistory

/-! 仅在这四条真实主线所属的模组，公告名与正式事件名一致。按
    F1.事件逐条取证，绝不将 MZ.E3 的伪造标题当作正式效果名。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace HistoryAt
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}

abbrev Plan := Nat × String × String × String × String

def Modes (m k : String) :=
  (m = "BTX" ∧ k = "BTX.R3") ∨ (m = "BTX+" ∧ k = "BTX+.R3") ∨
  (m = "AHR" ∧ k = "AHR.R1") ∨ (m = "LL" ∧ k = "LL.R4")

def historical := ["BTX.R3","BTX+.R3","AHR.R1","LL.R4"]

theorem cases_for {m : String} (side : RuleSide m k true) (wanted : k ∈ historical) :
    Modes m k := by
  let ruleOK := fun
    | V.pair (.key "模组" mode) (.pair (.key "规则" key) _) =>
      !historical.contains key || ((mode == "BTX" && key == "BTX.R3") ||
        (mode == "BTX+" && key == "BTX+.R3") || (mode == "AHR" && key == "AHR.R1") ||
        (mode == "LL" && key == "LL.R4"))
    | _ => true
  have all : (Rule.Progress.items Constants.rules).all ruleOK = true := by decide +kernel
  obtain ⟨_,mem⟩ := side
  have known := List.all_eq_true.mp all _ mem
  simpa only [ruleOK,Modes,List.contains_iff_mem.mpr wanted,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc] using known

theorem registered {note actor} (dec : Decoded r g cap i d)
    (m : (num,title,note,k,actor) ∈ d.ordered) : k ∈ Make.events r.m title := by
  have line : d.ordered.lookup num = some (title,note,k,actor) := Calendar.read_back m
  obtain ⟨today⟩ := on_date dec .blank (fun _ => "") (show Scheduled d num title from
    ⟨_,_,_,line⟩)
  have atDay := today.before
  have row : items (exactScope r g d) num title = [⟨k,actor⟩] := by
    simp [items,exactScope,fromAddress,line]
  rw [row,readItem,exact_day,decimal_index] at atDay
  have id : Item.mk k actor = today.t := Option.some.inj atDay
  have wide := today.after
  rw [← id,readItem] at wide
  simp only [Bind.bind,Option.bind_eq_some] at wide
  obtain ⟨_,_,pos⟩ := wide
  have valid : Item.mk k actor ∈ (Make.events r.m title).flatMap (fun code =>
      (if (Item.mk code "").crowd then Make.boards else g.names).map (Item.mk code)) :=
    List.mem_of_getElem? pos
  obtain ⟨code,ok,atEntry⟩ := List.mem_flatMap.mp valid
  obtain ⟨name,_,eq⟩ := List.mem_map.mp atEntry
  injection eq with same _
  exact same ▸ ok

theorem official {m : String} (game : m ≠ "MZ") (ok : k ∈ Make.events m title) :
    (m,k,title) ∈ incidentRows ∧ (Item.mk k "").actual = title := by
  unfold Make.events at ok
  rw [incident_contents] at ok
  obtain ⟨v,inside,hit⟩ := List.mem_filterMap.mp ok
  obtain ⟨⟨r,c,label⟩,mem,rfl⟩ := List.mem_map.mp inside
  simp only [incidentRow] at hit
  split at hit
  · rename_i yes
    cases hit
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
    obtain ⟨rfl,real|fake⟩ := yes
    · subst label
      exact ⟨mem,beq_iff_eq.mp (List.all_eq_true.mp same_titles _ mem)⟩
    · have shape : incidentRows.all (fun x => x.2.1 != "MZ.E3" || x.1 == "MZ") := by decide +kernel
      have bad := List.all_eq_true.mp shape _ mem
      simp [fake,game] at bad
  · contradiction

theorem pair_codes {m : String} (game : m = "AHR" ∨ m = "LL")
    (ok : k ∈ Make.events m title) :
    ((if m = "AHR" then ["AHR.E9","AHR.E10"] else ["LL.E10","LL.E2"]).contains k =
     (if m = "AHR" then ["遗失物","遗言"] else ["遗言","代行者"]).contains title) := by
  have shape : incidentRows.all (fun x =>
      (x.1 != "AHR" || (["AHR.E9","AHR.E10"].contains x.2.1 == ["遗失物","遗言"].contains x.2.2)) &&
      (x.1 != "LL" || (["LL.E10","LL.E2"].contains x.2.1 == ["遗言","代行者"].contains x.2.2))) := by decide +kernel
  have mem := (official (by rcases game with rfl|rfl <;> decide) ok).1
  obtain ⟨ahr,ll⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape _ mem)
  rcases game with rfl|rfl
  · exact beq_iff_eq.mp ahr
  · exact beq_iff_eq.mp ll

end HistoryAt

end Joint.ModuleSupport.Delta
