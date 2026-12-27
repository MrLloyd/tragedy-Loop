import Calculus.Syntax
import Space.Factors
namespace Rule

def V.ty : V → Ty
  | .n _ => .nat
  | .b _ => .bit
  | .key s _ => .key s
  | .pair x y => .pair (V.ty x) (V.ty y)
  | .many k t _ => .many k t
  | .null t => .opt t
  | .just a => .opt (V.ty a)

/-- 规范枚举仅用于有限值的确定性存储。序列保序，袋保重。 -/
def arrange {α : Type} [DecidableEq α] (k : Kind) (le : α → α → Bool) (xs : List α) :=
  match k with
  | .seq => xs
  | .set => Space.uniq (xs.mergeSort le)
  | .bag => xs.mergeSort le

def V.pack (k : Kind) (t : Ty) (xs : List V) :=
  V.many k t (arrange k (fun a b => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress)) xs)

mutual
  def V.valid : V → Bool
    | .pair x y => V.valid x && V.valid y
    | .many k t xs =>
      (if k == .seq || xs.isEmpty then true else V.many k t xs == V.pack k t xs) && V.validItems t xs
    | .just v => V.valid v
    | _ => true
  def V.validItems (t : Ty) : List V → Bool
    | [] => true
    | x::xs => (x.ty == t && x.valid) && V.validItems t xs
end

@[simp] theorem V.valid_items (t : Ty) (xs : List V) :
    V.validItems t xs = xs.all (fun x => x.ty == t && x.valid) := by
  induction xs <;> simp_all [V.validItems]

/-- 序列无需重排，空集与空袋已经规范。与按完整打包值比较的方程相同。 -/
theorem V.valid_many (k t xs) :
    (V.many k t xs).valid = (V.many k t xs == V.pack k t xs &&
      xs.all fun v => v.ty == t && V.valid v) := by
  rw [V.valid,V.valid_items]
  cases k <;> cases xs <;> simp [V.pack,arrange,Space.uniq]

def Unary.check : Unary → Ty → Option Ty
  | .text,.key _ | .text,.nat => some (.key "文本")
  | .fst,.pair a _ => some a
  | .snd,.pair _ b => some b
  | .not,.bit => some .bit
  | .just,a => some (.opt a)
  | .present,.opt _ => some .bit
  | .len,.many .. => some .nat
  | .range,.nat => some (.many .seq .nat)
  | .cast k,.many _ a | .one k,a => some (.many k a)
  | _,_ => none

def Binary.check (op : Binary) (a b : Ty) : Option Ty :=
  match op, a, b with
  | .joinText,.key l,.key r => if l == "文本" && r == "文本" then some (.key "文本") else none
  | .pair,_,_ => some (.pair a b)
  | .eq,_,_ => if a == b then some .bit else none
  | .le,.nat,.nat | .lt,.nat,.nat | .or,.bit,.bit | .and,.bit,.bit => some .bit
  | .add,.nat,.nat | .sub,.nat,.nat | .mul,.nat,.nat => some .nat
  | .div,.nat,.nat | .mod,.nat,.nat => some (.opt .nat)
  | .append,.many ..,_ => if a == b then some a else none
  | .member,.many _ t,_ => if t == b then some .bit else none
  | .count,.many _ t,_ => if t == b then some .nat else none
  | .index,.many .seq t,.nat => some (.opt t)
  | .getD,.opt t,_ => if t == b then some t else none
  | .replicate,.nat,_ => some (.many .seq b)
  | _,_,_ => none

def Unary.apply : Unary → V → Result V
  | .text,.key _ x => .ok (.key "文本" x)
  | .text,.n x => .ok (.key "文本" (toString x))
  | .fst,.pair x _ => .ok x
  | .snd,.pair _ y => .ok y
  | .not,.b b => .ok (.b (!b))
  | .just,x => .ok (.just x)
  | .present,.just _ => .ok (.b true)
  | .present,.null _ => .ok (.b false)
  | .len,.many _ _ xs => .ok (.n xs.length)
  | .range,.n n => .ok (.many .seq .nat ((List.range n).map V.n))
  | .cast k,.many _ t xs => .ok (.pack k t xs)
  | .one k,x => .ok (.many k x.ty [x])
  | _,_ => .error "一元类型"

def Binary.apply : Binary → V → V → Result V
  | .joinText,.key l x,.key r y =>
    if l == "文本" && r == "文本" then .ok (.key "文本" (x ++ y)) else .error "非文本拼接"
  | .pair,x,y => .ok (.pair x y)
  | .eq,x,y => .ok (.b (x == y))
  | .le,.n x,.n y => .ok (.b (x ≤ y))
  | .lt,.n x,.n y => .ok (.b (x < y))
  | .or,.b x,.b y => .ok (.b (x || y))
  | .and,.b x,.b y => .ok (.b (x && y))
  | .add,.n x,.n y => .ok (.n (x+y))
  | .sub,.n x,.n y => .ok (.n (x-y))
  | .mul,.n x,.n y => .ok (.n (x*y))
  | .div,.n x,.n y => .ok (if y == 0 then .null .nat else .just (.n (x/y)))
  | .mod,.n x,.n y => .ok (if y == 0 then .null .nat else .just (.n (x%y)))
  | .append,.many k t xs,.many _ _ ys => .ok (.pack k t (xs ++ ys))
  | .member,.many _ _ xs,v => .ok (.b (xs.contains v))
  | .count,.many _ _ xs,v => .ok (.n (xs.count v))
  | .index,.many .seq t xs,.n i => .ok ((xs[i]?.map V.just).getD (.null t))
  | .getD,.just x,_ => .ok x
  | .getD,.null _,y => .ok y
  | .replicate,.n n,x => .ok (.many .seq x.ty (List.replicate n x))
  | _,_,_ => .error "二元类型"

end Rule
