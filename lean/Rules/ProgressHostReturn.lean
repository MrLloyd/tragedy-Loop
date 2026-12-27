import Rules.ProgressHost
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def openCommit := (f "openDone").cat (Flow.grantOne (f "openingKey"))

def hostWrites (n : Node) :=
  (!["轮初附身提交","轮初附身完成","轮初步尾"].contains n.key ||
    (stableField n "openingKey" && stableField n "openDone")) &&
  (n.key != "轮初附身尾" || singleWrite n "openDone" openCommit)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1400000 in
theorem host_graph : Round.program.nodes.all hostWrites = true := by decide +kernel

theorem Transit.keep_host {s t n env g l out k}
    (e : Transit s t l n env g out) (pc : s.pc = pcAt k)
    (keys : k ∈ ["轮初附身提交","轮初附身完成","轮初步尾"]) :
    t.now.lookup "openingKey" = s.now.lookup "openingKey" ∧
    t.now.lookup "openDone" = s.now.lookup "openDone" := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp host_graph _ e.mem)).1
  rw [← same_pc (e.pc.symm.trans pc)] at keys
  simp only [List.contains_iff_mem.mpr keys,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  exact ⟨e.unchanged h.1,e.unchanged h.2⟩

theorem Transit.store_host {s t n env g l out k xs}
    (e : Transit s t l n env g out) (pc : s.pc = pcAt "轮初附身尾")
    (read : s.now.lookup "openDone" = some (.many .seq Casting.textT xs))
    (held : s.now.lookup "openingKey" = some k) :
    t.now.lookup "openDone" = some (.many .seq Casting.textT (xs ++ [k])) := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp host_graph _ e.mem)).2
  simp only [same_pc (e.pc.symm.trans pc),bne_self_eq_false,Bool.false_or] at h
  obtain ⟨_,value,actual⟩ := e.write h
  rw [any_view e.mem] at value
  have a := window (s := s) (pt := 0) (key := "openDone") (t := seqT Casting.textT) (by decide +kernel)
  have b := window (s := s) (pt := 0) (key := "openingKey") (t := Casting.textT) (by decide +kernel)
  rw [openCommit,E.cat,eval.eq_5,Flow.grantOne,E.one,eval.eq_4,
    field_now (a.trans read),field_now (b.trans held)] at value
  cases value
  exact actual

def unspent (options recorded : List V) := options.filter fun k => !(recorded.contains k)

theorem one_used {codes used : List V} {k}
    (has : k ∈ codes) (unused : k ∉ used) :
    (unspent codes (used ++ [k])).length < (unspent codes used).length := by
  have h := Finale.Answers.fewer (key := k) (xs := unspent codes used)
    (List.mem_filter.mpr ⟨has,by simp [unused]⟩)
  have eq : unspent codes (used ++ [k]) = (unspent codes used).filter (fun a => !(a == k)) := by
    rw [unspent,unspent,List.filter_filter]
    congr 1
    funext x
    by_cases e : x = k
    · subst x; simp
    · simp [e]
  rw [eq]
  exact h

theorem host_drop {c first s m t l}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (pc : s.pc = pcAt "轮初任意") (edge : step Round.program s l = .ok m)
    (mid : m.pc = pcAt "轮初附身提交") (path : Leg m t) (dest : t.pc = pcAt "轮初任意") :
    hostLeft t < hostLeft s := by
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨k,valid,unused,holding,kept⟩ := host_pick verified full pc edge mid
  have start := Reach.extend reach edge
  obtain ⟨a,_,ea,pa,la⟩ := Leg.advance verified init start path mid dest (by decide)
    (by decide : ("轮初附身提交","轮初附身尾") ∈ onlyNext)
  have ra := Reach.extend start ea
  obtain ⟨b,_,eb,pb,lb⟩ := Leg.advance verified init ra la pa dest (by decide)
    (by decide : ("轮初附身尾","轮初附身完成") ∈ onlyNext)
  have rb := Reach.extend ra eb
  obtain ⟨z,_,ec,pz,lz⟩ := Leg.advance verified init rb lb pb dest (by decide)
    (by decide : ("轮初附身完成","轮初步尾") ∈ onlyNext)
  have rz := Reach.extend rb ec
  obtain ⟨u,_,ed,pu,lu⟩ := Leg.advance verified init rz lz pz dest (by decide)
    (by decide : ("轮初步尾","轮初任意") ∈ onlyNext)
  have same := lu.halted pu (by decide)
  subst u
  obtain ⟨_,_,_,_,x⟩ := transit verified init start ea
  obtain ⟨_,_,_,_,y⟩ := transit verified init ra eb
  obtain ⟨_,_,_,_,z⟩ := transit verified init rb ec
  obtain ⟨_,_,_,_,w⟩ := transit verified init rz ed
  have g : grant Round.program.schema 0 .now "openDone" = some (seqT Casting.textT) := by decide +kernel
  obtain ⟨_,initial,ok⟩ := state_read full g
  obtain ⟨xs,rfl,_⟩ := typed_many ok
  obtain ⟨move,stay⟩ := x.keep_host mid (by decide)
  have saved := y.store_host pa (stay.trans (kept.trans initial)) (move.trans holding)
  have final := (w.keep_host pz (by decide)).2.trans ((z.keep_host pb (by decide)).2.trans saved)
  simp only [hostLeft,Invariant.items,initial,final] at unused ⊢
  exact one_used valid unused

end Rule.Progress
