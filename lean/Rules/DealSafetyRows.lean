import Rules.DealProof
import Space.SafetyExact

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety

/-- 通用 flat 组合律。分量函数只在证明中表述逐项规范，程序始终解释原表达。 -/
theorem fold_rows {α : Type} {encode : α → V} {lib : Library} {s : Snapshot} {env : Row} {name : String} {t : Ty}
    {xs : List α} {body : E} {f : α → List V}
    (one : ∀ x ∈ xs, ∀ vs : List V,
      ∃ b, eval lib s ((name,encode x)::("累计." ++ name,.many .seq t vs)::env) body =
        .ok (.many .seq b (f x))) (zs : List V) :
    (xs.map encode).foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat body)) (.many .seq t zs) = .ok (.many .seq t (zs ++ xs.flatMap f)) := by
  induction xs generalizing zs with
  | nil => simp [List.foldlM]
           rfl
  | cons x xs ih =>
    obtain ⟨b,h⟩ := one x (by simp) zs
    have ne : ("累计." ++ name == name) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have z := congrArg String.length (beq_iff_eq.mp eq)
      simp at z
      exact (by decide : "累计.".length ≠ 0) z
    have step : eval lib s ((name,encode x)::("累计." ++ name,.many .seq t zs)::env)
        ((acc name).cat body) = .ok (.many .seq t (zs ++ f x)) := by
      simp only [acc,v,E.cat,eval.eq_5,eval.eq_2,h,List.lookup_cons,ne,beq_self_eq_true,
        need,Bind.bind,Except.bind,Binary.apply]
      rfl
    rw [List.map_cons,List.foldlM_cons,step,List.flatMap_cons,← List.append_assoc]
    exact ih (fun y hy => one y (by simp [hy])) _

theorem flat_rows {α : Type} {encode : α → V} {lib : Library} {s : Snapshot} {env : Row} {name : String} {a t : Ty}
    {source body : E} {xs : List α} {f : α → List V}
    (input : eval lib s env source = .ok (.many .seq a (xs.map encode)))
    (one : ∀ x ∈ xs, ∀ vs : List V,
      ∃ b, eval lib s ((name,encode x)::("累计." ++ name,.many .seq t vs)::env) body =
        .ok (.many .seq b (f x))) :
    eval lib s env (flat name source t body) = .ok (.many .seq t (xs.flatMap f)) := by
  rw [flat,eval.eq_8,input,E.empty,eval.eq_1]
  exact fold_rows one []

theorem field_now {lib : Library} {s : Snapshot} {env : Row} {name : String} {x : V}
    (look : s.now.lookup name = some x) : eval lib s env (f name) = .ok x := by
  simp only [f,eval.eq_3,readAt,look,need]

/-- 存放于行中的实物投影。身份由原主、种类及序号三者共同决定。 -/
structure Token where
  owner : String
  face : String
  serial : Nat
  spot : String
  whereAt : Option String := none
  deriving DecidableEq, Repr

def Token.id (a : Token) := V.pair (.key "席" a.owner) (.pair (.key "牌" a.face) (.n a.serial))
def Token.location (a : Token) := match a.whereAt with
  | none => V.null placeT
  | some x => V.just (.key "位置" x)
def Token.value (a : Token) := V.pair a.id (.pair (.key "牌区" a.spot) a.location)

def Holds (s : Snapshot) (xs : List Token) :=
  s.now.lookup "zones" = some (.many .seq entryT (xs.map Token.value))

theorem token_typed (a : Token) : Typed a.value entryT := by
  apply pair
  · apply pair
    · exact ⟨rfl,by simp [V.valid]⟩
    · exact pair ⟨rfl,by simp [V.valid]⟩ ⟨rfl,by simp [V.valid]⟩
  · apply pair
    · exact ⟨rfl,by simp [V.valid]⟩
    · unfold Token.location
      cases a.whereAt
      · exact ⟨rfl,by simp [V.valid]⟩
      · exact just ⟨rfl,by simp [V.valid]⟩

end Rule.Deal.Evidence

namespace Rule.Deal.Evidence
open Casting Rule.Space.Safety

def Token.available (p : String) (a : Token) : List V :=
  if a.owner = p ∧ a.spot = "手中" then [a.id] else []

def Token.occupied (a : Token) : List V :=
  if a.spot = "暗置" ∧ a.owner ≠ "J" then [.key "位置" (a.whereAt.getD "无位置")] else []

theorem hand_rows {s xs} (layout : Holds s xs) (lib : Library) (p : String) :
    eval lib s [("原主",.key "席" p)] (hand (v "原主") (f "zones")) =
      .ok (.many .seq instanceT (xs.flatMap (Token.available p))) := by
  unfold hand
  apply flat_rows (field_now layout)
  intro a _ zs
  refine ⟨instanceT,?_⟩
  simp [v,holder,zoneName,zone,E.first,E.second,E.key,E.eq,E.one,E.empty,both,E.b,
    eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,
    need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,Token.available,
    Token.value,Token.id,V.ty]
  by_cases own : a.owner = p <;> by_cases place : a.spot = "手中" <;> simp [own,place,instanceT,seatT,actionT]

theorem busy_rows {s xs} (layout : Holds s xs) (lib : Library) (env : Row) :
    eval lib s env busy = .ok (.many .seq placeT (xs.flatMap Token.occupied)) := by
  unfold busy
  apply flat_rows (field_now layout)
  intro a _ zs
  refine ⟨placeT,?_⟩
  simp [v,holder,zoneName,zone,E.first,E.second,E.key,E.eq,E.one,E.empty,both,E.b,isJ,seat,no,
    targetOf,pos,Casting.get,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,
    need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,Token.occupied,
    Token.value,Token.id,V.ty]
  by_cases place : a.spot = "暗置" <;> by_cases own : a.owner = "J" <;>
    simp [place,own,Token.location]
  cases a.whereAt <;> rfl

end Rule.Deal.Evidence
