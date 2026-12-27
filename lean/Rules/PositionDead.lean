import Rules.PositionDeadWrite
import Rules.ProgressTransit
import Rules.Certified

/-! 逐个核验正式程序的死者表写入。G3 既有同边冻结并提交，也有三处跨边冻结。
    后者在控制到达提交点时带入被冻结的死亡边来源。 -/
namespace Rule.Position.Dead
open Casting Space.Safety Space.Cost Machine Progress Source Event.Evidence Invariant
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def delayed (k : String) := ["异界提交","友好触发死亡","妹妹外层触发死亡"].contains k
def prepare (w : String × E) :=
  match w with
  | ("frozenDeath",.call "G3.冻结请求" _) => true
  | _ => false
def incoming (n : Node) : Target → Bool
  | .jump k => !delayed k || (n.effect.pre.isEmpty && n.effect.patch.any prepare)
  | _ => true

def reset (n : Node) :=
  (Agree.containsWrite n.effect.pre "dead" (expr "G5.清死") &&
    !(n.effect.patch.map Prod.fst).contains "dead") ||
  has n "dead" (expr "G5.清死")

def normal (n : Node) :=
  stableField n "dead" || singleWrite n "dead" revive ||
    (prior n "dead" && prior n "loc" && has n "dead" (expr "G3.死亡集") &&
      (Agree.containsWrite n.effect.pre "frozenDeath" (expr "G3.冻结死亡") ||
       (delayed n.key && prior n "frozenDeath")))

def checkedNode (n : Node) :=
  if n.key == "复原" || n.key == "决战准备" then
    reset n && n.effect.exits.all (fun e => match target e.2 with
      | .jump k => !delayed k | _ => true)
  else normal n && n.effect.exits.all (fun e => incoming n (target e.2))

theorem writes : Round.program.nodes.all checkedNode = true := by decide +kernel

theorem visible : grant Round.program.schema 310 .now "frozenDeath" = some Death.changesTy :=
  by decide +kernel

def Prepared (s : State) :=
  ∀ k, s.pc = pcAt k → delayed k = true →
    ∃ v, s.now.lookup "frozenDeath" = some v ∧ Protected (located s.now) v

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem source_locations (s : State) :
    located (Source.view (snapshot s)).now = located s.now := by
  rw [located,Invariant.items,Source.view,restrict,visible_lookup Ledger.shared_fields.2.1]
  rfl

theorem prepare_mem {p : List (String × E)} (h : p.any prepare = true) :
    ∃ requests, ("frozenDeath", E.call "G3.冻结请求" requests) ∈ p := by
  obtain ⟨⟨k,e⟩,mem,yes⟩ := List.any_eq_true.mp h
  unfold prepare at yes
  split at yes
  · rename_i args eq
    rw [eq] at mem
    exact ⟨_,mem⟩
  · contradiction

theorem prepared_after (edge : Transit s t l n env g out) (inc : located s.now ⊆ located t.now)
    (ready : n.node.effect.exits.all (fun e => incoming n.node (target e.2)) = true) :
    Prepared t := by
  intro k pc dst
  have ok := List.all_eq_true.mp ready (g,out) edge.entry
  change incoming n.node (target out) = true at ok
  rw [edge.jump pc,incoming,dst] at ok
  obtain ⟨none,built⟩ := Bool.and_eq_true_iff.mp (show _ && _ from ok)
  obtain ⟨_,mem⟩ := prepare_mem built
  obtain ⟨v,e,read⟩ := simple_lookup edge.run edge.bound (List.isEmpty_iff.mp none) mem
  rw [Source.actual_view edge.mem] at e
  have cover := from_request request_link e
  rw [source_locations] at cover
  exact ⟨v,read,cover.more inc⟩

theorem reset_after (edge : Transit s t l n env g out) (w : reset n.node = true) : Holds t.now := by
  have empty : t.now.lookup "dead" = some (.many .seq cardT []) := by
    rcases Bool.or_eq_true_iff.mp w with pre | post
    · obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp pre
      obtain ⟨_,_,run,read⟩ := pre_lookup edge.run (Agree.containsWrite_mem pre)
        (by simpa using post)
      rw [read,cleared run]
    · obtain ⟨_,_,_,_,_,run,read⟩ :=
        commit_lookup edge.run edge.bound (Agree.containsWrite_mem post)
      rw [read,cleared run]
  simp [Holds,OnBoard,Invariant.items,empty]

theorem revived (edge : Transit s t l n env g out) (inc : located s.now ⊆ located t.now)
    (old : Holds s.now) (w : singleWrite n.node "dead" revive = true) : Holds t.now := by
  obtain ⟨none,write⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨_,e,read⟩ :=
    simple_lookup edge.run edge.bound (List.isEmpty_iff.mp none) (Agree.containsWrite_mem write)
  rw [Source.actual_view edge.mem] at e
  obtain ⟨ys,rfl,good⟩ := after_keep (Holds.visible (s := snapshot s) old) e
  rw [source_locations] at good
  rw [Holds,Invariant.items,read]
  exact good.more inc

theorem normal_after (edge : Transit s t l n env g out) (inc : located s.now ⊆ located t.now)
    (old : Holds s.now) (ready : Prepared s) (w : normal n.node = true) : Holds t.now := by
  simp only [normal,Bool.or_eq_true,Bool.and_eq_true] at w
  rcases w with (fixed|rev)|⟨⟨⟨keepDead,keepLoc⟩,post⟩,freeze⟩
  · rw [Holds,Invariant.items,edge.unchanged fixed]
    exact OnBoard.more old inc
  · exact revived edge inc old rev
  obtain ⟨before,mid,v,pre,inst,e,read⟩ :=
    commit_lookup edge.run edge.bound (Agree.containsWrite_mem post)
  rw [Source.actual_view edge.mem] at e
  have same (k : String) := before_value (s := s) (n := n.node)
    (env := env ++ n.env) (k := k) pre inst
  have loc : located (Source.view mid).now = located s.now := by
    rw [located,Invariant.items,Source.view,restrict,visible_lookup Ledger.shared_fields.2.1,
      same _ keepLoc]
    rfl
  have priorDead : Holds (Source.view mid).now := by
    rw [Holds,loc,Invariant.items,Source.view,restrict,visible_lookup Ledger.shared_fields.2.2,
      same _ keepDead]
    exact old
  have covered : ∃ x, (Source.view mid).now.lookup "frozenDeath" = some x ∧
      Protected (located (Source.view mid).now) x := by
    rw [loc,Source.view,restrict,visible_lookup visible]
    rcases freeze with now|⟨later,fixed⟩
    · obtain ⟨_,r,hit⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
        (env := env ++ n.env) pre (Agree.containsWrite_mem now)
      rw [Source.actual_view edge.mem] at r
      have good := pre_freeze r
      rw [source_locations] at good
      exact ⟨_,install_present inst hit,good⟩
    · rw [same _ fixed]
      exact ready _ edge.pc later
  obtain ⟨_,_,rfl,good⟩ := Dead.committed priorDead covered e
  rw [loc] at good
  rw [Holds,Invariant.items,read]
  exact good.more inc

theorem start {c first} (init : Flow.beginGame Round.program Round.extra c = .ok first) :
    Holds first.now ∧ Prepared first := by
  constructor
  · have dead := initial_field (k := "dead") (v := .many .seq cardT []) init
      (by decide) (by decide +kernel) rfl
    simp [Holds,OnBoard,Invariant.items,dead]
  · intro k pc yes
    cases same_pc ((Finale.initial_control init).2.symm.trans pc)
    contradiction

theorem after (edge : Transit s t l n env g out)
    (move : s.pc ≠ pcAt "复原" → s.pc ≠ pcAt "决战准备" → located s.now ⊆ located t.now)
    (old : Holds s.now) (ready : Prepared s) : Holds t.now ∧ Prepared t := by
  have check := List.all_eq_true.mp writes _ edge.mem
  unfold checkedNode at check
  split at check
  · obtain ⟨res,exits⟩ := Bool.and_eq_true_iff.mp check
    refine ⟨reset_after edge res,?_⟩
    intro k pc yes
    have ok := List.all_eq_true.mp exits (g,out) edge.entry
    simp only [edge.jump pc,yes,Bool.not_true,Bool.false_eq_true] at ok
  · rename_i ordinary
    have incl := move (fun eq => ordinary (by simp [same_pc (edge.pc.symm.trans eq)]))
      (fun eq => ordinary (by simp [same_pc (edge.pc.symm.trans eq)]))
    obtain ⟨ordinary,prep⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨normal_after edge incl old ready ordinary,prepared_after edge incl prep⟩

end Rule.Position.Dead

namespace Rule.Position
open Machine Space.Cost Invariant

theorem reachable_dead
    (move : ∀ {c first s t l}, Flow.beginGame Round.program Round.extra c = .ok first →
      Reach Round.program first s → step Round.program s l = .ok t →
      s.pc ≠ pcAt "复原" → s.pc ≠ pcAt "决战准备" → located s.now ⊆ located t.now)
    {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) :
    (∀ a ∈ items s.now "dead", a ∈ located s.now) ∧ (items s.now "dead").Nodup := by
  suffices all : Dead.Holds s.now ∧ Dead.Prepared s from ⟨fun _ h => all.1.1 h,all.1.2⟩
  induction reach with
  | initial => exact Dead.start init
  | extend old raw ih =>
    obtain ⟨_,_,_,_,ev⟩ := Progress.transit installed_verify init old raw
    exact Dead.after ev (move init old raw) ih.1 ih.2

end Rule.Position
