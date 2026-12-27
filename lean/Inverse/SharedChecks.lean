import Inverse.OpeningProof

/-! 对任意一页按原位置扫描。初始化、路径和投影共同使用首个解析结果。
    缓存接口要求对每个可构造缓存、每个输入保持正式函数的完整返回值。 -/
namespace Inverse.SharedChecks
open Lean Rule Rule.Machine OpeningProof

structure Checks (a : Audience) (h : String) (F O : Type) where
  parse : F → Json → Result Row × F
  check : O → Json → State → Result Bool × O
  parse_eq : ∀ f c, (parse f c).1 = Casting.parse c
  check_eq : ∀ o c t, (check o c t).1 = (observeHistory a c t).map (· == h)

section
open Rule.Casting Rule.Deal

/-- 直接使用已核验的行。下方的定义等式约束这段代码与正式初始化同步。 -/
def initRow (r : Row) : Result State := do
  let base := r ++ Flow.seed ++ Round.extra
  let s : Snapshot := ⟨base,base,[],[]⟩
  let p := Round.program
  let vals ← initialWrites.mapM fun w => do
    writeCheck ⟨p.schema,0,p.library⟩ w
    let val ← eval p.library (restrict p.schema 0 s) [] (expr w.root)
    return (w.field,val)
  let init ← install p.schema 0 s vals
  return ⟨init.now,.live (.run ⟨"首队长",[]⟩) [],[]⟩

theorem initRow_eq {c r} (hr : Casting.parse c = .ok r) : initRow r = start c := by
  change initRow r = (Casting.parse c).bind initRow
  simp only [hr,Except.bind]
end

variable {a : Audience} {h : String} {F O : Type}
  (k : Checks a h F O) (P : Row → String)

def paths (c : Json) (r : Row) (s : State) :
    O → List (List Label) → Hits × O
  | o, [] => ([],o)
  | o, p :: rest =>
    match replay Round.program s p with
    | .error _ => paths c r s o rest
    | .ok t =>
      let (v, next) := k.check o c t
      match v with
      | .error e => ([.error e],next)
      | .ok false => paths c r s next rest
      | .ok true => ([.ok ⟨P r,c⟩],next)

theorem paths_eq {c r} (hr : Casting.parse c = .ok r) (s : State)
    (o : O) (ps : List (List Label)) :
    (paths k P c r s o ps).1 = projectHits P (tryPaths a h c r s ps) := by
  induction ps generalizing o with
  | nil => rfl
  | cons p rest ih =>
    rw [paths,tryPaths]
    cases ht : replay Round.program s p with
    | error => exact ih o
    | ok t =>
      have chk := k.check_eq o c t
      cases ho : k.check o c t with
      | mk v next =>
        rw [ho] at chk
        change v = _ at chk
        cases hv : observeHistory a c t with
        | error e =>
          rw [hv] at chk
          simp [ho,chk,checkState,hv,Except.map,projectHits,Except.bind]
        | ok val =>
          rw [hv] at chk
          by_cases e : val = h
          · simp [ho,chk,checkState,hv,e,Except.map,projectHits,Except.bind,hr]
          · have ne : (val == h) = false := by simpa using e
            simpa [ho,chk,checkState,hv,e,ne,Except.map] using ih next

def one (ps : List (List Label)) (f : F) (o : O) (w : String) : Hits × F × O :=
  match Json.parse w with
  | .error _ => ([],f,o)
  | .ok c =>
    let (parsed, f') := k.parse f c
    match parsed with
    | .error _ => ([],f',o)
    | .ok r =>
      match initRow r with
      | .error e => ([.error e],f',o)
      | .ok s =>
        let (xs, o') := paths k P c r s o ps
        (xs,f',o')

theorem one_eq (ps : List (List Label)) (f : F) (o : O) (w : String) :
    (one k P ps f o w).1 = projectHits P (verify a h ps w) := by
  unfold one OpeningProof.verify
  cases hw : Json.parse w with
  | error => rfl
  | ok c =>
    have he := k.parse_eq f c
    cases hf : k.parse f c with
    | mk v f' =>
      rw [hf] at he
      change v = _ at he
      cases hr : Casting.parse c with
      | error => rw [hr] at he; cases he; simp [hf,hr,projectHits]
      | ok r =>
        rw [hr] at he
        cases he
        simp only [hf,hr,initRow_eq hr]
        cases hs : start c with
        | error => rfl
        | ok s => exact paths_eq k P hr s o ps

/-- 逆序累积命中，保留错误及原始页序。 -/
def scanPage (ps : List (List Label)) : F → O → Hits → List String → Hits
  | _,_,acc,[] => acc.reverse
  | f,o,acc,w :: rest =>
    let (xs,f',o') := one k P ps f o w
    scanPage ps f' o' (xs.reverse ++ acc) rest

theorem scanPage_eq (ps : List (List Label)) (f : F) (o : O) (acc : Hits) (ws : List String) :
    scanPage k P ps f o acc ws =
    acc.reverse ++ projectHits P (ws.flatMap (verify a h ps)) := by
  induction ws generalizing f o acc with
  | nil => simp [scanPage,projectHits]
  | cons w rest ih =>
    have he := one_eq k P ps f o w
    rw [scanPage]
    cases hs : one k P ps f o w with
    | mk xs pair =>
      obtain ⟨f',o'⟩ := pair
      rw [hs] at he
      change xs = _ at he
      simp [ih,he,projectHits,List.append_assoc]

end Inverse.SharedChecks
