import Space.Factors

/-! 冻结资源与有界赋值。类型 κ 是字段或实体键，υ 是可写的值。
    规则数据给出上限、可写键和值域。每个公式只读本批开始的池。 -/
namespace Rule.Space

variable {κ υ : Type}

structure Cell (κ : Type) where
  key : κ
  stock : Nat
  cap : Option Nat := none
  deriving Repr, DecidableEq

structure Limit (κ : Type) where
  keys : List κ
  cap : Nat
  deriving Repr, DecidableEq

structure Slot (κ υ : Type) where
  key : κ
  value : υ
  choices : List υ
  deriving Repr, DecidableEq

structure Pool (κ υ : Type) where
  cells : List (Cell κ) := []
  limits : List (Limit κ) := []
  slots : List (Slot κ υ) := []
  deriving Repr, DecidableEq

inductive Flow (κ : Type) where
  | inc (key : κ)
  | dec (key : κ)
  | shift (fromKey toKey : κ)
  deriving Repr, DecidableEq

inductive Demand (κ υ : Type) where
  | put (key : κ) (value : υ)
  | units (flow : Flow κ) (n : Nat)
  deriving Repr, DecidableEq

structure Req (κ υ : Type) where
  src : Nat
  action : Demand κ υ
  deriving Repr, DecidableEq

def Req.put (src : Nat) (k : κ) (v : υ) : Req κ υ := ⟨src,.put k v⟩
def Req.inc (src : Nat) (k : κ) (n : Nat) : Req κ υ := ⟨src,.units (.inc k) n⟩
def Req.dec (src : Nat) (k : κ) (n : Nat) : Req κ υ := ⟨src,.units (.dec k) n⟩
def Req.shift (src : Nat) (a b : κ) (n : Nat) : Req κ υ := ⟨src,.units (.shift a b) n⟩

abbrev Bag (κ υ : Type) := List (Req κ υ)

variable [DecidableEq κ]

def total (cs : List (Cell κ)) (g : Limit κ) :=
  ((cs.filter fun c => g.keys.contains c.key).map Cell.stock).sum

def Pool.wellFormed [DecidableEq υ] (b : Pool κ υ) : Bool :=
  let keys := b.cells.map Cell.key
  decide keys.Nodup && decide (b.slots.map Slot.key).Nodup &&
    b.cells.all (fun c => c.cap.all (c.stock ≤ ·)) &&
    b.slots.all (fun c => c.choices.contains c.value) &&
    b.limits.all (fun g => g.keys.all keys.contains && total b.cells g ≤ g.cap)

def Pool.admits [DecidableEq υ] (b : Pool κ υ) (r : Req κ υ) : Bool :=
  let keys := b.cells.map Cell.key
  match r.action with
  | .put k v => b.slots.any (fun c => c.key == k && c.choices.contains v)
  | .units (.inc k) _ | .units (.dec k) _ => keys.contains k
  | .units (.shift a z) _ => keys.contains a && keys.contains z

def mass (rs : Bag κ υ) (f : Flow κ) : Nat :=
  (rs.map fun r => match r.action with
    | .units g n => if f == g then n else 0
    | .put .. => 0).sum

def stock (rs : Bag κ υ) (c : Cell κ) : Nat :=
  c.stock - mass rs (.dec c.key)

def targets (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : List κ :=
  (b.cells.map Cell.key).filter (fun k => mass rs (.shift c.key k) > 0)

def sent (rs : Bag κ υ) (c : Cell κ) (z : κ) : Nat :=
  min (stock rs c) (mass rs (.shift c.key z))

def outgoing (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : Nat :=
  ((targets b rs c).map (sent rs c)).sum

def incoming (b : Pool κ υ) (rs : Bag κ υ) (z : κ) : Nat :=
  (b.cells.map (fun c => sent rs c z)).sum

/-- 同去向合计后取界。去向不唯一时必须有足够库存满足全部要求。 -/
def enough (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : Prop :=
  (targets b rs c).length ≤ 1 ∨
    ((targets b rs c).map (fun z => mass rs (.shift c.key z))).sum ≤ stock rs c

instance (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : Decidable (enough b rs c) := by
  unfold enough; infer_instance

/-- 新增只可占用批前余量。重叠的共享容量取最紧的上界。 -/
def credit (b : Pool κ υ) (rs : Bag κ υ) (k : κ) : Nat :=
  b.limits.foldl (fun n g =>
    if k ∈ g.keys then min n (g.cap - total b.cells g) else n) (mass rs (.inc k))

def balance (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : Cell κ :=
  let amount := stock rs c - outgoing b rs c + incoming b rs c.key + credit b rs c.key
  { c with stock := min amount (c.cap.getD amount) }

def computed (b : Pool κ υ) (rs : Bag κ υ) := b.cells.map (balance b rs)

/-- 与赋值请求次序无关，实际写入之前须验证所有指定同值。 -/
def write [DecidableEq υ] (rs : Bag κ υ) (c : Slot κ υ) : Slot κ υ :=
  let val := c.choices.find? (fun v => rs.any (fun r => r.action == .put c.key v))
  { c with value := val.getD c.value }

def result [DecidableEq υ] (b : Pool κ υ) (rs : Bag κ υ) : Pool κ υ :=
  { b with cells := computed b rs, slots := b.slots.map (write rs) }

theorem stock_bound (rs : Bag κ υ) (c : Cell κ) : stock rs c ≤ c.stock :=
  Nat.sub_le .. 

theorem sent_bound (rs : Bag κ υ) (c : Cell κ) (z : κ) :
    sent rs c z ≤ stock rs c ∧ sent rs c z ≤ mass rs (.shift c.key z) :=
  ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩

theorem debit_bound (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) (h : enough b rs c) :
    outgoing b rs c ≤ stock rs c := by
  unfold outgoing
  rcases h with single|all
  · generalize targets b rs c = zs at *
    cases zs with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simpa using (sent_bound rs c a).1
      | cons z xs => simp at single
  · apply Nat.le_trans _ all
    generalize targets b rs c = zs
    induction zs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (sent_bound rs c a).2 ih

theorem balance_bound (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ)
    {cap : Nat} (h : c.cap = some cap) : (balance b rs c).stock ≤ cap := by
  simp [balance,h,Nat.min_le_right]

theorem credit_bound (b : Pool κ υ) (rs : Bag κ υ) (k : κ) :
    credit b rs k ≤ mass rs (.inc k) := by
  unfold credit
  generalize b.limits = gs
  generalize mass rs (.inc k) = n
  induction gs generalizing n with
  | nil => simp
  | cons a gs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (ih _) (by split <;> simp [Nat.min_le_left])

theorem add_mass (xs ys : Bag κ υ) (f : Flow κ) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  unfold mass
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem permutation_mass {xs ys : Bag κ υ} (h : xs.Perm ys) (f : Flow κ) :
    mass xs f = mass ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,ih]
  | swap x y xs =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem permutation_balance (b : Pool κ υ) {xs ys : Bag κ υ} (h : xs.Perm ys) :
    balance b xs = balance b ys := by
  funext c
  have key : sent xs c = sent ys c := by
    funext z
    simp only [sent,stock,permutation_mass h]
  simp only [balance,stock,outgoing,incoming,targets,key,sent,credit,permutation_mass h]

end Rule.Space
