import Protagonist.ModuleRoundBulletin
import Protagonist.ModuleEndGuard

/-! 第 301 步的同一中盘决定 inLoop 的追加和真实对外“发生”公告。
    先验证逐步写入，再对任意前缀累计，不把 303 的调用当作新日期。 -/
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


namespace HistoryAt
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}

def Occurs (rs : List Read) (cycle : Nat) (title : String) :=
  ∃ r ∈ rs, r.kind = "事件" ∧ r.prior.cycle = cycle ∧ r.msg.2.head?.getD "" = title ∧
    r.msg.2[1]? = some "发生"

def Stored (s : State) (num : Nat) := V.n num ∈ Invariant.items s.now "inLoop"

def Entry (d : Digits) (s : State) (title : String) :=
  ∃ num, Stored s num ∧ Scheduled d num title

def Journal (d : Digits) (s : State) (a : String) :=
  ∀ title, Occurs (records {} 0 (visible s a)) (loopN s) title ↔ Entry d s title

theorem event_point (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (mem : b ∈ slice s a ms) (kind : b.kind = "事件") : n.node.point = 301 := by
  obtain ⟨_,_,_,_,_,_,step⟩ := from_step init prev act.norm act.lab act.sent
  obtain ⟨m,inside,tag,_⟩ := original_event mem kind step
  exact ((step.names init prev inside).resolve_left (fun bad => bad.1 tag)).1

theorem occurrence_nodes : Round.program.nodes.all (fun n =>
    if n.point == 301 then Rule.Source.prior n "inLoop" &&
      Agree.containsWrite n.effect.patch "inLoop" (Event.dayRecord "inLoop")
    else if n.key == "复原" then
      Agree.containsWrite n.effect.pre "inLoop" (.empty .seq .nat) &&
      !(n.effect.patch.map Prod.fst).contains "inLoop"
    else stableField n "inLoop") := by decide +kernel

theorem real_write (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s)
    (step : FromStep s n l ms env mid raw old post wire)
    (run : execute Round.program s n l = .ok t) (point : n.node.point = 301)
    (date : s.now.lookup "day" = some (.n num)) :
    ∃ flag, eval Round.program.library (Rule.Source.view mid) env Event.passed = .ok (.b flag) ∧
      ∀ k, Stored t k ↔ Stored s k ∨ k = num ∧ flag = true := by
  have cert := List.all_eq_true.mp occurrence_nodes _ step.node
  rw [point,beq_self_eq_true,if_pos rfl,Bool.and_eq_true] at cert
  obtain ⟨_,written,put⟩ := step.after
  obtain ⟨val,evaluated,hit⟩ := written_eval written (Agree.containsWrite_mem cert.2)
  have saved : t.now.lookup "inLoop" = some val := by
    rw [step.recorded run];exact install_present put hit
  have day : (Rule.Source.view mid).now.lookup "day" = some (.n num) :=
    (visible_lookup (by rfl) _).trans ((step.frame (at_301 step.node point).1).trans date)
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init prev).1.1 "inLoop" _ rfl
  obtain ⟨dates,rfl,_⟩ := typed_many ty
  change s.now.lookup "inLoop" = some (.many .seq .nat dates) at read
  have before : (Rule.Source.view mid).now.lookup "inLoop" = some (.many .seq .nat dates) :=
    (visible_lookup (by rfl) _).trans ((step.frame cert.1).trans read)
  rw [Rule.Source.actual_view step.node] at evaluated
  rcases or_cond evaluated with ⟨hit,write⟩|⟨hit,write⟩
  · refine ⟨true,hit,?_⟩
    rw [E.cat,eval.eq_5,field_now before,Event.one,E.one,eval.eq_4,field_now day] at write
    cases write
    intro k
    simp [Stored,Invariant.items,saved,read,V.pack,arrange]
  · refine ⟨false,hit,?_⟩
    rw [field_now before] at write
    cases write
    intro k
    simp [Stored,Invariant.items,saved,read]

end HistoryAt

end Joint.ModuleSupport.Delta
