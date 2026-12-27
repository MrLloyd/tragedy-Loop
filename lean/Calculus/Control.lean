import Calculus.Book
import Space.Binding

namespace Rule.Control

/-- 静态地址的输入布局随表给定，动态帧没有执行体。 -/
structure Frame where
  address : String
  env : Row
  deriving DecidableEq, Repr

structure Entry where
  address : String
  params : Layout
  deriving DecidableEq, Repr

def Valid (table : List Entry) (f : Frame) :=
  (⟨f.address, f.env.map (fun kv => (kv.1,kv.2.ty))⟩ : Entry) ∈ table ∧
  (f.env.map Prod.fst).Nodup ∧ ∀ v ∈ f.env, v.2.valid = true

/-- 同步收集不展开为串行写入。普通和中断地址必须同时存在。 -/
inductive Work where
  | run (f : Frame)
  | together (first : Frame) (rest : List Frame)
  | resume (normal cut : Frame)
  deriving DecidableEq, Repr

def Work.ok (table : List Entry) : Work → Prop
  | .run f => Valid table f
  | .together f fs => Valid table f ∧ ∀ a ∈ fs, Valid table a
  | .resume a b => Valid table a ∧ Valid table b

inductive Block where
  | unit (f : Frame)
  | batch (f : Frame) (others : List Frame)
  | thenDo (a b : Block)
  | invoke (sub : Block) (normal cut : Frame)
  deriving DecidableEq, Repr

def Block.ok (table : List Entry) : Block → Prop
  | .unit f => Valid table f
  | .batch f fs => Valid table f ∧ ∀ a ∈ fs, Valid table a
  | .thenDo a b => a.ok table ∧ b.ok table
  | .invoke b n c => b.ok table ∧ Valid table n ∧ Valid table c

def Block.push : Block → List Work → List Work
  | .unit f, tail => .run f :: tail
  | .batch f fs, tail => .together f fs :: tail
  | .thenDo a b, tail => a.push (b.push tail)
  | .invoke b n c, tail => b.push (.resume n c :: tail)

def acceptsTail (table : List Entry) (xs : List Work) := ∀ w ∈ xs, w.ok table

theorem stack_compose (table : List Entry) (b : Block) (tail : List Work) :
    acceptsTail table (b.push tail) ↔ b.ok table ∧ acceptsTail table tail := by
  induction b generalizing tail with
  | unit f => simp [acceptsTail,Block.push,Block.ok,Work.ok]
  | batch f fs => simp [acceptsTail,Block.push,Block.ok,Work.ok]
  | thenDo a b ia ib => simp only [Block.push,ia,ib,Block.ok,and_assoc]
  | invoke b n c ih =>
    rw [Block.push,ih]
    simp [acceptsTail,Block.ok,Work.ok,and_assoc]

theorem keeps_tail (b : Block) (tail : List Work) :
    b.push tail = b.push [] ++ tail := by
  induction b generalizing tail with
  | unit | batch => rfl
  | thenDo a b ia ib => simp only [Block.push,ia (b.push tail),ia (b.push [] ++ tail),ib tail,ia (b.push []),List.append_assoc]
  | invoke b n c ih =>
    rw [Block.push,Block.push,ih (.resume n c :: tail),ih [.resume n c]]
    simp

def resume (cut : Bool) (normal interrupt : Frame) : Frame :=
  if cut then interrupt else normal

theorem return_safe {table a b tail}
    (h : acceptsTail table (.resume a b :: tail)) (cut : Bool) :
    acceptsTail table (.run (resume cut a b) :: tail) := by
  simp [acceptsTail,Work.ok] at h
  cases cut <;> simp [acceptsTail,Work.ok,resume,h.1.1,h.1.2,h.2] <;> exact h.2

inductive Cursor where
  | live (hd : Work) (tail : List Work)
  | finish (first : String) (rest : List String)
  deriving DecidableEq, Repr

def enter : List Work → Result Cursor
  | [] => .error "丢失续点"
  | w::ws => .ok (.live w ws)

def leave (cut : Bool) : List Work → Result Cursor
  | .resume n c :: ws => .ok (.live (.run (resume cut n c)) ws)
  | _ => .error "丢失调用返回"

def finish : List String → Result Cursor
  | [] => .error "缺胜者"
  | w::ws => .ok (.finish w ws)

theorem enter_total (b : Block) (tail : List Work) :
    ∃ hd rest, enter (b.push tail) = .ok (.live hd rest) := by
  induction b generalizing tail with
  | unit | batch => exact ⟨_,_,rfl⟩
  | thenDo a b ia _ => exact ia (b.push tail)
  | invoke b n c ih => exact ih (.resume n c :: tail)

theorem returning (cut : Bool) (x y : Frame) (tail : List Work) :
    leave cut (.resume x y :: tail) = .ok (.live (.run (if cut then y else x)) tail) := rfl

end Rule.Control
