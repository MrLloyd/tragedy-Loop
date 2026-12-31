import Protagonist.FourthReady

/-! 仅供证明。按 Json.compress.go 的工作表顺序重插对象键。
    当前生成域只有五层容器，最深一条是顶层、名单、卡、来源列、来源对。 -/
namespace Joint.Fourth.Wire
open Lean Rule SlotRelation CastStage CastWire
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {g : Input} {b : Seed} {d : Digits} {cap i : Nat} {j u : Json}

def reinsert : Nat → Json → Json
  | 0, j => j
  | n + 1, .obj t => Json.mkObj (t.fold (fun out k v => (k, reinsert n v)::out) [])
  | n + 1, .arr xs => .arr (xs.map (reinsert n))
  | _+1, j => j

def ordered (j : Json) := reinsert 5 j


theorem next {α β : Type} {x : Result α} {k : α → Result β} {y : β} (z : α)
    (first : x = .ok z) (last : k z = .ok y) : x >>= k = .ok y :=
  SlotBridge.bindOK.mpr ⟨z,first,last⟩

def order (t : Bool) (n : Nat) (j : Json) := if t then reinsert n j else j
theorem array_order (n : Nat) (xs : List Json) :
    reinsert (n+1) (.arr xs.toArray) = .arr (xs.map (reinsert n)).toArray := by
  simp [reinsert]

theorem source_order (xs : List (String × Nat)) :
    reinsert 2 (.arr (xs.map toJson).toArray) = .arr (xs.map toJson).toArray := by
  rw [array_order 1,List.map_map]
  have eq : (reinsert 1) ∘ (@toJson (String × Nat) _) = toJson := by
    funext p
    obtain ⟨k,n⟩ := p; rfl
  rw [eq]

theorem x_order (xs : List String) : reinsert 4 (toJson xs) = toJson xs := by
  rw [array_json,array_order 3,List.map_map]
  have eq : (reinsert 3) ∘ (@toJson String _) = toJson := by funext k;rfl
  rw [eq]

theorem option_order {n : Nat} (x : Option String) (y : Option Nat) :
    reinsert (n+1) (toJson x) = toJson x ∧ reinsert (n+1) (toJson y) = toJson y := by
  cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem extra_field (b : Seed) (g : Input) (d : Digits) (mode : Bool) :
    (order mode 5 (d.json b g)).getObjVal? "extra" = .ok (order mode 4 d.ex) := by
  simp only [Digits.json]
  cases b.d <;> cases mode <;> simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert] <;> rfl

end Joint.Fourth.Wire
