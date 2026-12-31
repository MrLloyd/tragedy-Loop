import Protagonist.FirstSupport

namespace Joint.RawSupport
open Rule SlotRelation

/-- 仅对成功解码的同一行取真实来源。形式装载失败的情况留给正式制作。 -/
def slots (r : Row) : Bool :=
  match Formal.load r allowAll with
  | .ok (g,xs) => g.possible && g.exactTest xs
  | .error _ => true

def reject (q : Query) (raw : Init.Parsed) : Bool :=
  match raw with
  | .ok (_, .ok r) => !FirstSupport.keep q r || !slots r || CastFilter.conflict raw
  | _ => false

abbrev Rejected (q : Query) := {w : String // reject q (Init.readFields (Lean.Json.parse w)) = true}

theorem stable {q old : Query} (h : q.extendsOld old = true) (raw : Init.Parsed) :
    reject q raw = reject old raw := by
  simp only [Query.extendsOld,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,header⟩,_⟩,cols⟩,_⟩ := h
  simp only [reject,FirstSupport.keep,header,cols]

def carry {q old : Query} (h : q.extendsOld old = true) (x : Rejected old) : Rejected q :=
  ⟨x.val,(stable h _).trans x.property⟩

theorem same {q old : Query} (h : q.extendsOld old = true) (es : List (Rejected old))
    (w : String) :
    (es.map (carry h)).any (fun x => x.val == w) = es.any (fun x => x.val == w) := by
  simp [List.any_map,carry,Function.comp_def]

end Joint.RawSupport
