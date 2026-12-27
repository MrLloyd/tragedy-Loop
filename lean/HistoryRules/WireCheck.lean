import HistoryRules.Protocol

/-! 在成功请求上一直核到实际构造的 JSON 对象，入口无需另行选择证明版本。 -/
namespace HistoryRules.Wire
open Lean Rule Inverse

private theorem bound {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (eq : (x >>= f) = .ok y) : ∃ i, x = .ok i ∧ f i = .ok y := by
  cases x with
  | error => contradiction
  | ok i => exact ⟨i,rfl,eq⟩

/-- 从命中列表逐键取出同一项携带的配置，不改变顺序或长度。 -/
def Paired (xs : Hits) : List String → List Json → Prop
  | [], [] => True
  | k::ks, c::cs =>
    (∃ w, Except.ok w ∈ xs ∧ w.key = k ∧ w.config = c) ∧ Paired xs ks cs
  | _, _ => False

private def representative (xs : Hits) (k : String) : Result Json := do
  let some (.ok w) := xs.find? (fun x => x.toOption.any fun w => w.key == k)
    | throw "缺少候选代表"
  return w.config

theorem pair_ok {xs : Hits} {ks : List String} {cs : List Json}
    (ok : ks.mapM (representative xs) = .ok cs) : Paired xs ks cs := by
  induction ks generalizing cs with
  | nil => cases Except.ok.inj ok; exact True.intro
  | cons k ks ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨c,e,h⟩ := bound ok
    obtain ⟨rest,more,eq⟩ := bound h
    cases Except.ok.inj eq
    refine And.intro ?_ (ih more)
    unfold representative at e
    split at e
    next w found =>
      have key := List.find?_some found
      simp only [Except.toOption,Option.any_some,beq_iff_eq] at key
      exact ⟨w,List.mem_of_find?_eq_some found,key,Except.ok.inj e⟩
    next => contradiction

theorem reply_keys {xs : Hits} {counts : Counts} {shared : Nat} {body : Json}
    (ok : reply xs counts shared = .ok body) :
    ∃ configs : List Json, Paired xs (keys xs) configs ∧ body = Json.mkObj [("complete",.bool false),("keys",toJson (keys xs)),
      ("configs",toJson configs),("stats",(toJson counts).setObjVal! "expressions" (toJson shared))] := by
  unfold reply at ok
  obtain ⟨_,_,e⟩ := bound ok
  obtain ⟨cs,es,e'⟩ := bound e
  exact ⟨cs,pair_ok es,(Except.ok.inj e').symm⟩

def readStarts (j : Json) : Result (Option (List String)) :=
  match j.getObjVal? "starts" with
  | .ok v => (fromJson? (α := List String) v).map some
  | .error _ => pure none

theorem request_ok {saved next : Option Saved} {j body : Json}
    (ok : request saved j = .ok (next,body)) :
    ∃ (op seat : String) (a : Audience) (history : Json) (h : String) (d : Nat)
        (starts : Option (List String)) (z : ResultSet) (configs : List Json),
    j.getObjValAs? String "op" = .ok op ∧ j.getObjValAs? String "audience" = .ok seat ∧
    audience seat = .ok a ∧ j.getObjVal? "history" = .ok history ∧
    normalizeHistory a history = .ok h ∧ j.getObjValAs? Nat "stage" = .ok d ∧
    readStarts j = .ok starts ∧ ask saved op a h d starts = .ok z ∧
    z.Ok a (if op = "advance" then (saved.map Saved.starts).getD [] else starts.getD []) h d ∧
    next = (if op == "solve" then saved else some z.saved) ∧
    Paired z.hits (keys z.hits) configs ∧
    body = Json.mkObj [("complete",.bool false),("keys",toJson (keys z.hits)),
      ("configs",toJson configs),
      ("stats",(toJson z.counts).setObjVal! "expressions" (toJson z.expressions))] := by
  unfold request at ok
  obtain ⟨op,e1,r1⟩ := bound ok
  obtain ⟨seat,e2,r2⟩ := bound r1
  obtain ⟨a,e3,r3⟩ := bound r2
  obtain ⟨history,e4,r4⟩ := bound r3
  obtain ⟨h,e5,r5⟩ := bound r4
  obtain ⟨d,e6,r6⟩ := bound r5
  cases he : j.getObjVal? "starts" <;> simp only [he] at r6
  all_goals
    obtain ⟨starts,e7,r7⟩ := bound r6
    obtain ⟨z,e8,r8⟩ := bound r7
    obtain ⟨b,e9,r9⟩ := bound r8
    obtain ⟨cs,pairs,ec⟩ := reply_keys e9
    have endEq := Prod.mk.inj (Except.ok.inj r9)
    refine ⟨op,seat,a,history,h,d,starts,z,cs,e1,e2,e3,e4,e5,e6,?_,e8,
      ask_ok e8,endEq.1.symm,pairs,endEq.2.symm.trans ec⟩
    unfold readStarts
    rw [he]
    exact e7

end HistoryRules.Wire
