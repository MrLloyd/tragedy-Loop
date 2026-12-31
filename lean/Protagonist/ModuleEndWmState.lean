import Protagonist.ModuleEndCombine

/-! WM 槽在所有正式可达状态上有值。把实值和轮内“升过槽”标志
    同时读到当前步所用快照，计算分支不额外假设槽值是否存在。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Rising
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round


def flagged (s : State) := decide (s.now.lookup "raises" = some (.b true))
def Edge (s t : State) :=
  flagged t = true ↔ flagged s = true ∨ gauge s.now < gauge t.now

structure Reads (s : State) (snap : Snapshot) : Prop where
  wm : snap.now.lookup "m" = some (.key "模组" "WM")
  amount : snap.now.lookup "meter" = some (.just (.n (gauge s.now)))
  history : snap.now.lookup "raises" = some (.b (flagged s))

def needed := ["m","meter","raises","x"]

theorem visible : needed.all (fun k => (grant program.schema 310 .now k).isSome) := by decide +kernel

theorem get_start (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach program root s) (wm : r.m = "WM")
    (same : ∀ k ∈ needed, snap.now.lookup k = s.now.lookup k) : Reads s snap := by
  have mode : s.now.lookup "m" = some (.key "模组" "WM") := by
    rw [←wm];exact configured dec init prev (k:="m") (by decide)
  obtain ⟨v,amount⟩ := Friendly.Evidence.Meter.reachable_meter init.1 prev mode
  have full := (Invariant.reachable_layout init.1 prev).1
  obtain ⟨_,read,ty⟩ := full.1 "meter" _ rfl
  change s.now.lookup "meter" = _ at read
  rw [amount] at read;cases read
  rcases typed_opt ty with impossible|⟨_,eq,typ⟩
  · contradiction
  cases eq
  obtain ⟨num,rfl⟩ := typed_nat typ
  obtain ⟨_,out,flag⟩ := full.1 "raises" _ rfl
  obtain ⟨f,rfl⟩ := typed_bit flag
  change s.now.lookup "raises" = _ at out
  refine ⟨(same _ (by decide)).trans mode,?_,?_⟩
  · rw [same _ (by decide),gauge,amount]
  · rw [same _ (by decide),flagged,out]
    cases f <;> simp

theorem reads (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach program root s) (wm : r.m = "WM")
    (h : FromStep s n l ms env mid raw old post wire)
    (access : needed.all (Rule.Source.prior n.node)) :
    Reads s (Rule.Source.view mid) ∧
    (Rule.Source.view mid).now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则"))) := by
  have same (k) (mem : k ∈ needed) : (Rule.Source.view mid).now.lookup k = s.now.lookup k := by
    obtain ⟨_,accessed⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp visible k mem)
    exact (visible_lookup accessed _).trans (h.frame (List.all_eq_true.mp access k mem))
  exact ⟨get_start dec init prev wm same,
    (same _ (by decide)).trans (configured dec init prev (k:="x") (by decide))⟩

theorem Reads.test (h : Reads s snap) (lib : Library) (env : Row) (name : String) :
    eval lib snap env (moduleIs name) = .ok (.b ("WM" == name)) := by
  rw [moduleIs,E.eq,eval.eq_5,field_now h.wm,E.key,eval.eq_1]
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Death.key_test]

theorem Reads.present (h : Reads s snap) (lib : Library) (env : Row) :
    eval lib snap env (Casting.present (f "meter")) = .ok (.b true) := by
  rw [Casting.present,eval.eq_4,field_now h.amount];rfl

theorem Reads.meter (h : Reads s snap) (lib : Library) (env : Row) :
    eval lib snap env Stock.meter = .ok (.n (gauge s.now)) := by
  rw [Stock.meter,Casting.get,eval.eq_5,field_now h.amount,E.n,eval.eq_1];rfl

theorem Reads.plus (h : Reads s snap) (lib : Library) (env : Row) :
    eval lib snap env increaseMeter = .ok (.just (.n (gauge s.now+1))) := by
  rw [increaseMeter,Stock.mapMeter,Death.eval_cond (h.present _ _),if_pos rfl,eval.eq_4,
    inc,eval.eq_5,h.meter,E.n,eval.eq_1];rfl

theorem recorded {m f : E}
    (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute program s n l = .ok t)
    (both : (containsWrite n.node.effect.patch "meter" m && containsWrite n.node.effect.patch "raises" f) = true)
    {num : Nat} {flag : Bool}
    (meter : eval program.library (Rule.Source.view mid) env m = .ok (.just (.n num)))
    (raises : eval program.library (Rule.Source.view mid) env f = .ok (.b flag))
    (eq : flag = true ↔ flagged s = true ∨ gauge s.now < num) : Edge s t := by
  obtain ⟨_,first,amount⟩ := patch_at h ran (containsWrite_mem (Bool.and_eq_true_iff.mp both).1)
  obtain ⟨_,second,history⟩ := patch_at h ran (containsWrite_mem (Bool.and_eq_true_iff.mp both).2)
  rw [meter] at first;cases first
  rw [raises] at second;cases second
  rw [Edge,flagged,decide_eq_true_iff,history,Option.some.injEq,V.b.injEq,show gauge t.now = num by rw [gauge,amount]]
  exact eq

end Rising

end Joint.ModuleSupport.Delta
