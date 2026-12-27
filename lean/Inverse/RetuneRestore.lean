import Inverse.RetuneInitial
import Inverse.Cutoff

/-! 沿实际控制图反推首盘之前的全部源地址，再用同一标签重放。 -/
namespace Inverse.Retune
open Lean Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private theorem sources_checked : ("轮初强制" :: addresses).all (fun k =>
    (sources Finale.launch k).all fun src => addresses.contains src.1) = true := by
  decide +kernel

private theorem predecessor {k j m} (h : k ∈ "轮初强制" :: addresses)
    (src : (j,m) ∈ sources Finale.launch k) : j ∈ addresses :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp sources_checked k h) _ src)

private theorem endpoint {arcs start log pc} (t : Tape arcs start log pc) :
    (log.getLast?.map Event.next).getD start = pc := by
  cases t with
  | nil => rfl
  | snoc => simp

/-- 未到复原的每个前缀也作证。从第一次复原逆推不会误入直接放弃分支。 -/
private theorem replay_tape {c : Json} {s t u : State} {k : String}
    (init : Inverse.start c = .ok s) (eq : StateEq s t)
    (path : Reach Round.program s u) (pc : u.pc = pcAt k) (hk : k ∈ "轮初强制" :: addresses)
    (tape : Tape Finale.launch (pcAt "首队长") u.log (pcAt k)) :
    ∃ v, replay Round.program t (u.log.map Event.label) = .ok v ∧ StateEq u v := by
  induction path generalizing k with
  | initial =>
    rw [Cutoff.start_empty init]
    exact ⟨_,rfl,eq⟩
  | @extend w u l past edge ih =>
    obtain ⟨ms,logEq,_⟩ := exact_event edge
    rcases tape_incoming Finale.launch_flat tape with ⟨_,empty⟩ |
        ⟨xs,ev,j,m,last,_,prior,src,_⟩
    · simp [logEq] at empty
    have rows : w.log = xs := by
      have he := congrArg List.dropLast (logEq.symm.trans last)
      simpa only [List.dropLast_concat] using he
    subst xs
    have prev : w.pc = pcAt j :=
      (endpoint (Finale.control_prefix init past)).symm.trans (endpoint prior)
    have hj := predecessor hk src
    obtain ⟨v,run,inter⟩ := ih prev (List.mem_cons_of_mem _ hj) prior
    obtain ⟨v',success,same⟩ := step_sim inter prev hj edge
    refine ⟨v',?_,same⟩
    rw [logEq,List.map_append,replay_add,run]
    simp only [List.map_cons,List.map_nil,Except.bind,replay,success]

theorem StateEq.restore {u v : State} (eq : StateEq u v) (cut : Cutoff.FirstRestore u) :
    Cutoff.FirstRestore v := by
  refine ⟨eq.pc.symm.trans cut.1,?_⟩
  intro ev mem hit
  have pos : pcAt "轮初强制" ∈ v.log.dropLast.map Event.next :=
    List.mem_map.mpr ⟨ev,mem,hit⟩
  rw [List.map_dropLast,← eq.control,← List.map_dropLast] at pos
  obtain ⟨e,he,hn⟩ := List.mem_map.mp pos
  exact cut.2 e he hn

/-- 不以状态相等代替观察相等。每一个实际标签均得到相同决策域、消息和退出点。 -/
theorem replay_restore {c : Json} {s t u : State} {ls : List Label}
    (init : Inverse.start c = .ok s) (eq : StateEq s t)
    (run : replay Round.program s ls = .ok u) (cut : Cutoff.FirstRestore u) :
    ∃ v, replay Round.program t ls = .ok v ∧ StateEq u v ∧ Cutoff.FirstRestore v := by
  have path := replay_reach run
  have tape := Cutoff.first_launch init path cut
  obtain ⟨v,rv,same⟩ := replay_tape init eq path cut.1 List.mem_cons_self tape
  rw [Cutoff.replay_log run,Cutoff.start_empty init,List.map_nil,List.nil_append] at rv
  exact ⟨v,rv,same,same.restore cut⟩

theorem opening_restore {c d : Json} {r t : Row} {s u : State} {ls : List Label}
    (hr : Casting.parse c = .ok r) (hd : Casting.parse d = .ok t) (eq : RowEq r t)
    (init : Inverse.start c = .ok s)
    (run : replay Round.program s ls = .ok u) (cut : Cutoff.FirstRestore u) :
    ∃ s' v, Inverse.start d = .ok s' ∧ replay Round.program s' ls = .ok v ∧
      Cutoff.FirstRestore v ∧ ∀ a, observeHistory a c u = observeHistory a d v := by
  obtain ⟨s',hs,initial⟩ := start_sim hr hd eq init
  obtain ⟨v,hv,same,last⟩ := replay_restore init initial run cut
  exact ⟨s',v,hs,hv,last,fun a => same.history a c d⟩

/-- 对每个 y∈ℕ，只需另一份 JSON 解码为代入行，重新验证、初始化与重放均随之成立。 -/
theorem retune_restore {c d : Json} {r : Row} {s u : State} {ls : List Label} {y : Nat}
    (hr : Casting.parse c = .ok r) (hd : Casting.decode d = .ok (HermitCasting.retune y r))
    (init : Inverse.start c = .ok s)
    (run : replay Round.program s ls = .ok u) (cut : Cutoff.FirstRestore u) :
    ∃ t v, Inverse.start d = .ok t ∧ replay Round.program t ls = .ok v ∧
      Cutoff.FirstRestore v ∧ ∀ a, observeHistory a c u = observeHistory a d v := by
  have valid := ((Casting.legal_iff c r).mp hr).2
  have parsed := (Casting.legal_iff d _).mpr ⟨hd,(HermitCasting.retune_valid_iff r y).mpr valid⟩
  apply opening_restore hr parsed _ init run cut
  exact fun k hk _ => (HermitCasting.retune_other y r k hk).symm

end Inverse.Retune
