import Protagonist.ModuleRoundEntry

/-! 分流前唯一快照和下轮复原前盘在 G6、轮初读取的各坐标上一致。
    首轮则准确标记没有上轮，且上轮死亡名单为空。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}

def original := ["loc","dead","meter","tokens"]
def history := ["hasPrev","prevLoc","prevDead","prevMeter","prevTokens"]

structure Saved (r : Row) : Prop where
  flag : r.lookup "hasPrev" = some (.b true)
  loc : r.lookup "prevLoc" = r.lookup "loc"
  dead : r.lookup "prevDead" = r.lookup "dead"
  meter : r.lookup "prevMeter" = r.lookup "meter"
  tokens : r.lookup "prevTokens" = r.lookup "tokens"

def Prior (s : State) := (s.now.lookup "hasPrev" = some (.b false) ∧
    s.now.lookup "prevDead" = some (.many .seq cardT []) ∧ loopN s = 1) ∨
    (Saved s.now ∧ 1 < loopN s)

def save (n : Node) := n.point == 82 && original.all (stableField n) &&
  singleWrite n "hasPrev" (expr "G5.已有上轮") &&
  singleWrite n "prevLoc" (expr "G5.存所在") &&
  singleWrite n "prevDead" (expr "G5.存死") &&
  singleWrite n "prevMeter" (expr "G5.存槽") &&
  singleWrite n "prevTokens" (expr "G5.存筹")

def saveArc (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => (k != "分流" || save n) &&
    (!startKeys.contains k || ((original ++ history).all (stableField n) &&
      ((startKeys.contains n.key && stableField n "loop") ||
       (n.key == "分流" && ["商议","手下初区"].contains k))))
  | _ => true

theorem savedArcs : program.nodes.all fun n => n.effect.exits.all fun q =>
    saveArc n (target q.2) := by decide +kernel

variable {guard : E} {out : Machine.Exit}

theorem field_copy (edge : Transit s t l n env guard out) (point : n.node.point = 82)
    {key name col : String} {ty : Ty} (front : singleWrite n.node key (expr name) = true)
    (link : Linked program.library name "_单位" (f col)) (same : stableField n.node col = true)
    (visible : grant program.schema 82 .now col = some ty) :
    t.now.lookup key = t.now.lookup col := by
  obtain ⟨v,read,finish⟩ := edge.write front
  rw [point,unit_call link,f,eval.eq_3,readAt] at read
  rw [edge.unchanged same,←window visible,need_hit read,finish]

theorem save_now (edge : Transit s t l n env guard out) (ok : save n.node = true) :
    Saved t.now := by
  simp only [save,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨point,stable⟩,yes⟩,loc⟩,dead⟩,meter⟩,tokens⟩ := ok
  constructor
  · obtain ⟨v,read,finish⟩ := edge.write yes
    have link : Linked program.library "G5.已有上轮" "_单位" (.b true) := ⟨_,_,rfl,rfl,rfl⟩
    rw [unit_call link,E.b,eval.eq_1] at read
    cases read
    exact finish
  · exact field_copy edge point loc ⟨_,_,rfl,rfl,rfl⟩ (stable _ (by decide))
      (ty := .many .seq locT) (by decide +kernel)
  · exact field_copy edge point dead ⟨_,_,rfl,rfl,rfl⟩ (stable _ (by decide))
      (ty := .many .seq cardT) (by decide +kernel)
  · exact field_copy edge point meter ⟨_,_,rfl,rfl,rfl⟩ (stable _ (by decide))
      (ty := .opt .nat) (by decide +kernel)
  · exact field_copy edge point tokens ⟨_,_,rfl,rfl,rfl⟩ (stable _ (by decide))
      (ty := .many .seq countT) (by decide +kernel)

theorem saved (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (pc : s.pc = pcAt "分流") : Saved s.now := by
  cases prev with
  | initial =>
    exact False.elim ((by decide : "首队长" ≠ "分流")
      (same_pc ((Finale.initial_control init).2.symm.trans pc)))
  | @extend s t l prev edge =>
    obtain ⟨_,_,g,out,h⟩ := transit Invariant.installed_verify init prev edge
    have ok := List.all_eq_true.mp (List.all_eq_true.mp savedArcs _ h.mem) (g,out) h.entry
    rw [h.jump pc] at ok
    exact save_now h (by simpa using (Bool.and_eq_true_iff.mp ok).1)

theorem Saved.pass (h : Saved s.now)
    (eq : ∀ k ∈ original ++ history, t.now.lookup k = s.now.lookup k) : Saved t.now := by
  constructor
  · exact (eq _ (by decide)).trans h.flag
  · rw [eq _ (by decide),eq "loc" (by decide),h.loc]
  · rw [eq _ (by decide),eq "dead" (by decide),h.dead]
  · rw [eq _ (by decide),eq "meter" (by decide),h.meter]
  · rw [eq _ (by decide),eq "tokens" (by decide),h.tokens]

theorem prior_state (init : Flow.beginGame program extra j = .ok root)
    (reach : Reach program root t) {k : String} (pc : t.pc = pcAt k) (early : k ∈ startKeys) :
    Prior t := by
  induction reach generalizing k with
  | initial =>
    exact .inl ⟨initial_field init (by decide) (by decide +kernel) rfl,
      initial_field init (by decide) (by decide +kernel) rfl,
      by rw [loopN,Invariant.nat,(initial_time init).1]⟩
  | @extend s t l prev edge ih =>
    obtain ⟨_,_,g,out,h⟩ := transit Invariant.installed_verify init prev edge
    have ok := List.all_eq_true.mp (List.all_eq_true.mp savedArcs _ h.mem) (g,out) h.entry
    rw [h.jump pc] at ok
    replace ok := (Bool.and_eq_true_iff.mp ok).2
    simp only [List.contains_iff_mem.mpr early,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.all_eq_true] at ok
    have eq : ∀ k ∈ original ++ history, t.now.lookup k = s.now.lookup k :=
      fun k m => h.unchanged (ok.1 k m)
    rcases ok.2 with ⟨start,same⟩ | ⟨branch,route⟩
    · have cycle : loopN t = loopN s := by rw [loopN,loopN,Invariant.nat,Invariant.nat,h.unchanged same]
      rcases ih h.pc start with ⟨no,empty,one⟩|⟨snap,old⟩
      · exact .inl ⟨(eq _ (by decide)).trans no,(eq _ (by decide)).trans empty,cycle.trans one⟩
      · exact .inr ⟨snap.pass eq,cycle.symm ▸ old⟩
    · have jump : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at route
        rcases route with rfl|rfl <;> simp [pc]
      have before := h.pc.trans (congrArg pcAt branch)
      have lt := (h.loop_advance (Invariant.reachable_layout init prev).1).2.2 before jump
      exact .inr ⟨(saved init prev before).pass eq,
        Nat.lt_of_le_of_lt (reachable_clock Invariant.installed_verify init prev).1 lt⟩

end Joint.ModuleSupport.Delta.StartRound
