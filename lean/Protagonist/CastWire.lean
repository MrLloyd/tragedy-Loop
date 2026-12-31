import Protagonist.CastAddress

/-! 从实际原地址的日期、名单、原槽写法取回 Casting.decode 的三列。
    不假设未显写的来源可替换为语义库存，日期和名单均保留原次序。 -/
namespace Joint.CastWire
open Lean Rule CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

theorem array_json {α : Type} [ToJson α] (xs : List α) :
    toJson xs = Json.arr (xs.map toJson).toArray := by
  change Json.arr (Array.map toJson xs.toArray) = _
  simp

theorem jsons (xs : List Json) : toJson xs = Json.arr xs.toArray := by
  change Json.arr (Array.map id xs.toArray) = _
  simp

theorem map_rows {α β γ : Type} {f : α → Result β} {put : γ → α} {take : γ → β}
    (all : ∀ u, f (put u) = .ok (take u)) (xs : List γ) :
    (xs.map put).mapM f = .ok (xs.map take) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.mapM_cons,all,ih]
    rfl

abbrev Entry := Nat × String × String × String × String

def asJson : Entry → Json
  | (a,b,c,k,z) => Json.mkObj [("day",toJson a),("title",.str b),("note",.str c),
      ("event",.str k),("actor",.str z),("secret",.str "")]

theorem days (ds : Make.Calendar) (ns : List Nat) :
    Make.calendarJson ds ns = (byDate ds ns).map asJson := by
  unfold Make.calendarJson byDate
  rw [List.map_filterMap]
  congr 1
  funext n
  cases e : ds.lookup n <;> rfl

theorem lift_lookup (ys : Given) (k : String) :
    (liftSlots ys).lookup k = (ys.lookup k).map some := by
  induction ys with
  | nil => rfl
  | cons p ys ih =>
    obtain ⟨u,v⟩ := p
    simp only [liftSlots,List.map_cons,List.lookup_cons]
    split
    · rfl
    · exact ih

theorem written_role (g : Input) (d : Digits) (k : String) :
    ((d.roles g).lookup k).join = (d.given g).lookup k := by
  have eq : d.roles g = liftSlots (d.given g) ++
      (if g.names.contains "模仿犯" then [("模仿犯",none)] else []) := by
    simp only [Digits.roles,Digits.given,named,List.zip_map_right,liftSlots,
      List.map_append,Prod.map,id]
    rfl
  rw [eq,List.lookup_append,lift_lookup]
  cases (d.given g).lookup k with
  | some r => rfl
  | none =>
    split
    · cases h : k == "模仿犯" <;> simp [List.lookup_cons,h]
    · rfl

def cardJson (g : Input) (d : Digits) (k : String) :=
  Make.cardJson g.roster.board (d.roles g) k

def faceJson (r : Slot) := Json.mkObj [("front",.str r.front),("back",toJson r.back)]

def source (x : String × Nat) := V.pair (.key "规则" x.1) (.n x.2)

def encodedCard (k : String) (r : Option Slot) (z : Option String) : Json :=
  let ss := (r.map Slot.sources).getD []
  Json.mkObj [("name",.str k),("role",(r.map faceJson).getD .null),
    ("origin",toJson z),("sources",Json.arr (ss.map toJson).toArray)]

theorem sent_card (g : Input) (d : Digits) (k : String) :
    cardJson g d k = encodedCard k ((d.given g).lookup k)
      (if k == "手下" then none else g.roster.board.lookup k) := by
  simp only [cardJson,Make.cardJson,written_role,array_json,encodedCard,faceJson]
  rfl

def decodedCard (k : String) (r : Option Slot) (z : Option String) : V :=
  let f := r.map fun w => V.just (.pair (.key "身份" w.front)
    ((w.back.map (V.just ∘ V.key "身份")).getD (.null Casting.roleT)))
  V.pair (.key "卡" k) (.pair (f.getD (.null Casting.faceT)) (.pair
    ((z.map (V.just ∘ V.key "区域")).getD (.null Casting.areaT))
    (.many .seq Casting.sourceT (((r.map Slot.sources).getD []).map source))))

theorem actual_card (g : Input) (d : Digits) (k : String) :
    card g (d.given g) k = decodedCard k ((d.given g).lookup k)
      (if k == "手下" then none else g.roster.board.lookup k) := rfl

end Joint.CastWire
