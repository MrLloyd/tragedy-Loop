import Protagonist.PartialRead

/-! 在只有已知制作字段的行上计算 F4。缺读保留，未构造初态或完整制作。 -/
namespace Joint.FirstSupport
open Lean Rule Machine

def shot (r : Row) := restrict Round.program.schema 0 ⟨r,r,[],[]⟩

def part (s : Snapshot) (op : String → E) (xs : List (String × String)) :=
  xs.mapM fun (k,f) => do
    return (k,Protocol.render (← eval Round.program.library s [] (op f)))

def base := [("m","m"),("talk","talk"),("loops","loops"),("days","days"),("d","d")]
def data := [("calendar","F4.公开日历"),("rules","F4.公开规则"),("roles","F4.公开身份"),
  ("incidents","F4.公开事件")]

def inspect (s : Snapshot) (seat : String) : Result Json := do
  let permit ← truth (← eval Round.program.library s [] (.call "F4.秘密许可" (.key "席" seat)))
  if permit then throw "跳过秘密列"
  let vals ← part s (.field .now ·) base
  let extra ← part s Casting.expr data
  return Json.mkObj (("secret",Json.null)::vals ++ extra)

def keep (q : Query) (r : Row) := (q.target.map Joint.View.seat).all fun seat =>
  match inspect (shot r) seat with
  | .error _ => true
  | .ok j => (readHeader j).toOption == some q.header

theorem part_more {s t : Snapshot} (h : PartialRead.Extends s t)
    {op xs ys} (ok : part s op xs = .ok ys) : part t op xs = .ok ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons a xs ih =>
    simp only [part,List.mapM_cons,SlotBridge.bindOK] at ok ⊢
    obtain ⟨b,⟨v,e,same⟩,bs,tail,e2⟩ := ok
    exact ⟨b,⟨v,PartialRead.success h e,same⟩,_,ih tail,e2⟩

theorem first {s root seat j} (c : Json)
    (h : PartialRead.Extends s (restrict Round.program.schema 0 (snapshot root)))
    (ok : inspect s seat = .ok j) :
    Protocol.first Round.program root c seat = .ok j := by
  simp only [inspect,SlotBridge.bindOK] at ok
  obtain ⟨v,e,b,permit,k⟩ := ok
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,SlotBridge.bindOK] at k
    obtain ⟨_,_,a,pa,d,pd,y⟩ := k
    simp only [Protocol.first,SlotBridge.bindOK]
    exact ⟨v,PartialRead.success h e,false,permit,a,part_more h pa,d,part_more h pd,y⟩
  · contradiction

theorem agrees {q : Query} {c r root} (ok : q.agrees c root = true)
    (h : PartialRead.Extends (shot r) (restrict Round.program.schema 0 (snapshot root))) :
    keep q r = true := by
  apply List.all_eq_true.mpr
  intro seat mem
  have w := List.all_eq_true.mp ok seat mem
  cases e : inspect (shot r) seat with
  | error => rfl
  | ok j =>
    rw [first c h e] at w
    exact w

end Joint.FirstSupport
