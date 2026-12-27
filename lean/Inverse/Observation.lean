import Rules.Round
import Rules.Protocol
import Calculus.Laws

namespace Inverse
open Lean Rule

inductive Audience where
  | one0 | one1 | one2 | team
  deriving Repr, DecidableEq, ToJson, FromJson

def Audience.seats : Audience → List String
  | .one0 => ["0"]
  | .one1 => ["1"]
  | .one2 => ["2"]
  | .team => ["0","1","2"]

theorem author_excluded (a : Audience) : "J" ∉ a.seats := by
  cases a <;> decide

namespace Observation
abbrev Message := String × List String

private def sorted (xs : List String) := xs.mergeSort (· ≤ ·)
private def pairs : List String → Result (List (List String))
  | [] => .ok []
  | [ _ ] => .error "需要成对的观察值"
  | k::v::xs => return [k,v] :: (← pairs xs)

def boardRow (xs : List String) : Result (List String) := do
  unless xs.getLast? == some ";" && xs.contains "=" do throw "盘面行不完整"
  match xs with
  | "标志"::name::"="::vs => return ["标志", name, "="] ++ sorted vs.dropLast ++ [";"]
  | _ => return xs

/-- 只规范一条消息内部的无序记录。自由文本不参与盘面语法。 -/
def message (m : Message) : Result Message := do
  let (k,vs) := m
  match k with
  | "盘面" =>
    let rows ← (vs.splitBy (fun x _ => x != ";")).mapM boardRow
    return (k, (rows.mergeSort (· ≤ ·)).flatten)
  | "手牌" | "复原" => return (k, ((← pairs vs).mergeSort (· ≤ ·)).flatten)
  | "资格" | "终局" | "同身份" => return (k, sorted vs)
  | _ => return m

def initial (j : Json) : Result Json := do
  if (← j.getObjVal? "secret") != .null then throw "主人公不能读取秘密配置"
  if (← j.getObj?).size != 10 then throw "初见字段数量不符"
  let _ ← (← j.getObjVal? "m").getStr?
  for k in ["talk","loops","days"] do
    let _ ← (← j.getObjVal? k).getNat?
  let _d : Option Nat ← fromJson? (← j.getObjVal? "d")
  for k in ["rules","roles","incidents"] do
    let _catalog : List String ← fromJson? (← j.getObjVal? k)
  let cal : List (Nat × String × String) ← fromJson? (← j.getObjVal? "calendar")
  let days := cal.mergeSort fun a b => a.1 ≤ b.1
  if (days.map Prod.fst).eraseDups.length != days.length then throw "日历日期重复"
  return j.setObjVal! "calendar" (toJson days)
end Observation

def normalizeView (j : Json) : Result Json := do
  if (← j.getObj?).size != 2 then throw "观察只接受初见和消息"
  let init ← Observation.initial (← j.getObjVal? "initial")
  let ms : List Observation.Message ← fromJson? (← j.getObjVal? "messages")
  return Json.mkObj [("initial",init), ("messages",toJson (← ms.mapM Observation.message))]

def normalizeHistory (a : Audience) (h : Json) : Result String := do
  match a with
  | .team =>
    let views ← h.getArr?
    if views.size != 3 then throw "联合观察须按 0、1、2 顺序提供三份历史"
    return (Json.arr (← views.mapM normalizeView)).compress
  | _ => return (← normalizeView h).compress

/-- 三席对同一前缀投影。使用公开接口的初见与全长消息，不向观察者暴露边数。 -/
def observeHistory (a : Audience) (c : Json) (s : Machine.State) : Result String := do
  let vs ← a.seats.mapM fun i => Protocol.view Round.program s c i s.log.length
  match vs with
  | [v] => normalizeHistory a v
  | _ => normalizeHistory a (toJson vs)

open Machine

/-- 不论候选制作和未投影日志如何变化，所需各席的可见输入相等就给出相同历史。 -/
theorem history_congr {a : Audience} {c d : Json} {s t : State}
    (first : ∀ i ∈ a.seats, Protocol.first Round.program s c i =
      Protocol.first Round.program t d i)
    (msgs : ∀ i ∈ a.seats, observe s i s.log.length = observe t i t.log.length) :
    observeHistory a c s = observeHistory a d t := by
  have same : ∀ xs : List String, xs ⊆ a.seats →
      xs.mapM (fun i => Protocol.view Round.program s c i s.log.length) =
      xs.mapM (fun i => Protocol.view Round.program t d i t.log.length) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons i xs ih =>
      intro h
      have mem := h (show i ∈ i :: xs from List.mem_cons_self)
      have vi : Protocol.view Round.program s c i s.log.length =
          Protocol.view Round.program t d i t.log.length := by
        unfold Protocol.view
        rw [first i mem, msgs i mem]
      rw [List.mapM_cons, List.mapM_cons, vi, ih (fun _ m => h (List.mem_cons_of_mem _ m))]
  unfold observeHistory
  rw [same a.seats (fun _ m => m)]

theorem silent_record {a : Audience} {c : Json} {s : State}
    {l : Label} {ms : List Message} {r : Row} {pc : Control.Cursor}
    (first : ∀ i ∈ a.seats, Protocol.first Round.program (record s l ms r pc) c i =
      Protocol.first Round.program s c i)
    (silent : ∀ i ∈ a.seats, project i ms = []) :
    observeHistory a c (record s l ms r pc) = observeHistory a c s := by
  apply history_congr first
  intro i mem
  exact (record_project s l ms r pc i).trans (by simp [silent i mem, observe])

end Inverse
