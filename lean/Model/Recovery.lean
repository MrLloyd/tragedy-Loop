import Model.Tables
namespace Forward

inductive Zone where
  | stock | hand | hidden (target : String) | revealed (target : String) | used | excluded
  deriving DecidableEq, Repr

def actionKey (c : Card) :=
  (match c.owner with | .author => "J." | .hero _ => "H.") ++ c.kind

/-- G6 按冻结盘上打出的希望总数同时回收。 -/
def recover (hopes : Nat) (c : Card) (whereAt : Zone) : Option Zone := do
  let row ← Tables.actions.find? (·.key == actionKey c)
  if hopes == 1 && c.kind == "希望+1" then return .excluded
  match whereAt with
  | .revealed _ => return if row.limited then .used else .hand
  | _ => return whereAt

end Forward
