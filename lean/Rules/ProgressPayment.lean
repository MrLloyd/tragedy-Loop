import Rules.ProgressLedger
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem ledger_path {c first s t j k record xs}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (path : Leg s t) (pc : s.pc = pcAt j) (dest : t.pc = pcAt k)
    (key : k ∈ ["五任意","九任意"]) (before : Owed j s record xs) :
    HistoryAt t (xs ++ record.toList) := by
  induction path generalizing j with
  | halt =>
    have same := same_pc (pc.symm.trans dest)
    subst j
    have final : (unpaid.contains k) = false := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl <;> decide
    simpa only [Owed,final,Bool.false_eq_true,if_false] using before
  | step off edge path ih =>
    have raw := (reviewStep_iff.mp edge).1
    have later := Reach.extend reach raw
    obtain ⟨_,_,_,_,e⟩ := transit verified init reach raw
    obtain ⟨_,next⟩ := path.live init later dest
    rw [← same_pc (e.pc.symm.trans pc)] at before
    exact ih later next dest (ledger_step verified init reach e edge off next path dest key before)

theorem original_history {c first s m k l}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (src : s.pc = pcAt k)
    (key : k ∈ ["五任意","九任意"]) (edge : step Round.program s l = .ok m) :
    ∃ xs, HistoryAt s xs ∧ HistoryAt m xs := by
  have full := (Invariant.reachable_layout init reach).1
  have read : grant Round.program.schema 0 .now "actDone" = some (seqT Round.stampT) := by decide +kernel
  obtain ⟨_,look,typed⟩ := state_read full read
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  obtain ⟨n,_,_,_,e⟩ := transit verified init reach edge
  have same := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ledger_graph _ e.mem)).2
  have all : ["五任意","九任意"] ⊆ ["五任意","六友好","九任意"] := by decide
  have some := all key
  rw [← same_pc (e.pc.symm.trans src)] at some
  simp only [List.contains_iff_mem.mpr some,Bool.not_true,Bool.false_or] at same
  exact ⟨_,look,(e.unchanged same).trans look⟩

theorem act_decrease {c first s m t k l}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (safe : Within s)
    (src : s.pc = pcAt k) (key : k ∈ ["五任意","九任意"])
    (edge : step Round.program s l = .ok m) (mid : m.pc = pcAt "任意提交")
    (path : Leg m t) (dest : t.pc = pcAt k) :
    actLeft t < actLeft s := by
  obtain ⟨stamp,mark,available,fresh⟩ := new_act verified init reach safe src key edge mid
  obtain ⟨xs,old,before⟩ := original_history verified init reach src key edge
  have initial : Owed "任意提交" m (some stamp) xs := ⟨before,_,rfl,mark⟩
  have after := ledger_path verified init (.extend reach edge) path mid dest key initial
  unfold HistoryAt at old after
  simp only [actLeft,Invariant.items,old,after,path.same_receipts,same_receipts edge] at fresh ⊢
  exact one_used available fresh

theorem act_retained {c first s m t j l}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (src : s.pc = pcAt "五任意")
    (edge : step Round.program s l = .ok m) (mid : m.pc = pcAt j)
    (friend : j = "拒绝判定" ∨ j = "御神木提交")
    (path : Leg m t) (dest : t.pc = pcAt "五任意") :
    actLeft t = actLeft s := by
  obtain ⟨xs,old,before⟩ := original_history verified init reach src (by decide) edge
  have outside : unpaid.contains j = false := by rcases friend with rfl|rfl <;> decide
  have initial : Owed j m none xs := by simpa only [Owed,outside,Bool.false_eq_true,if_false,Option.toList_none,List.append_nil] using before
  have after := ledger_path verified init (.extend reach edge) path mid dest (by decide) initial
  unfold HistoryAt at old after
  simp [actLeft,Invariant.items,old,after,path.same_receipts,same_receipts edge]

end Rule.Progress
