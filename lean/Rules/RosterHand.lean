import Rules.EventRoster
import Rules.AgreeExit

/-! G5、G9 的手下初区。凡制作中存在手下，首次轮前的实际守卫
    必然导向手下选择。所有后续写入均来自四版图选择域。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace Henchman

def chosen (s : State) := ∃ z ∈ boardNames, s.now.lookup "henchman" = some (.just (.key "区域" z))
def legal (s : State) := s.pc = pcAt "首队长" ∨ s.pc = pcAt "轮前" ∨ s.pc = pcAt "手下初区" ∨ chosen s

theorem hand_guard {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (hand : V.key "卡" "手下" ∈ Invariant.names s.now) (env : Row) :
    eval program.library (view 2 s) env (no Flow.hand) ≠ .ok (.b true) := by
  obtain ⟨_,xs,_,_,read,well⟩ := read_roster init reach
  have grant : grant program.schema 2 .now "roster" = some (seqT castT) := by decide +kernel
  have link : NameLink program.library := ⟨_,_,rfl,rfl,rfl⟩
  have names := names_exact (s:=view 2 s) link env ((window grant).trans read) well
  simp only [Invariant.names,Invariant.items,read] at hand
  simp only [no,Flow.hand,seen,E.has,eval.eq_4,eval.eq_5,names,card,E.key,eval.eq_1,Bind.bind,
    Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,List.contains_iff_mem.mpr hand]
  intro bad
  cases bad

theorem picked {lib s env m d b l}
    (offer : bindOffer lib s env (.select History.author boards) = .ok (m,d,b))
    (input : l ∈ d.enumerate) :
    ∃ z ∈ boardNames, bindValues b l = .ok [("输入",.key "区域" z)] := by
  rw [bindOffer,History.author,klist,boards,eval.eq_1,eval.eq_1] at offer
  cases offer
  change l ∈ (boardNames.map (V.key "区域")).map (fun v => [v]) at input
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp input
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨z,h,rfl⟩

theorem choose_eval (s z env) :
    eval program.library s (("输入",.key "区域" z)::env) (.call "G5.手下" Flow.x) =
    .ok (.just (.key "区域" z)) := by
  have linked : Linked program.library "G5.手下" "初区" (.un .just (v "初区")) := ⟨_,_,rfl,rfl,rfl⟩
  have h : eval program.library s (("输入",.key "区域" z)::env) Flow.x = .ok (.key "区域" z) := by
    rw [Flow.x,v,eval.eq_2]; rfl
  obtain ⟨_,eq⟩ := applied linked h
  rw [eq,eval.eq_4,v,eval.eq_2]
  rfl

theorem writer : program.nodes.all (fun n => n.key == "手下初区" ||
    !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "henchman") = true := by decide +kernel

theorem evolve {c first s l t} (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (edge : step program s l = .ok t)
    (hand : V.key "卡" "手下" ∈ Invariant.names s.now) (old : legal s) : legal t := by
  obtain ⟨n,norm,valid,exec⟩ := edge_iff.mp edge
  obtain ⟨f,pc,mem,k,_,offer⟩ := normalized_offer norm
  have here {a} (atA : s.pc = pcAt a) : n.node.key = a ∧ n.tail = [] := by
    rw [atA] at pc
    have name := congrArg Control.Frame.address
      (Control.Work.run.inj (Control.Cursor.live.inj pc).1)
    exact ⟨k.trans name.symm,(Control.Cursor.live.inj pc).2.symm⟩
  by_cases site : n.node.key = "手下初区"
  · have found : n.node ∈ rows "手下初区" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr site⟩
    change n.node ∈ [row "手下初区" 0] at found
    have eq := List.mem_singleton.mp found
    have want : n.node.offer = .select History.author boards := by rw [eq]; rfl
    rw [want] at offer
    have inDom := (Space.Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
      ((accepts_iff _ _).mpr valid)).2
    obtain ⟨z,hz,bound⟩ := picked offer inDom
    obtain ⟨val,e,now⟩ := simple_lookup (x := .call "G5.手下" Flow.x) (k := "henchman") exec bound
      (by rw [eq]; rfl) (by rw [eq]; exact List.mem_cons_self ..)
    rw [List.singleton_append,choose_eval] at e
    cases e
    exact .inr (.inr (.inr ⟨z,hz,now⟩))
  rcases old with start|before|select|⟨z,hz,read⟩
  · obtain ⟨addr,tail⟩ := here start
    have found : n.node ∈ rows "首队长" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr addr⟩
    change n.node ∈ [row "首队长" 0] at found
    obtain ⟨_,g,out,_,entry,_,land⟩ := Agree.taken_exit exec
    rw [List.mem_singleton.mp found] at entry
    change (g,out) ∈ [(.b true,Flow.jump "轮前")] at entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp entry)
    rw [tail] at land
    exact .inr (.inl (Except.ok.inj land).symm)
  · obtain ⟨addr,tail⟩ := here before
    have found : n.node ∈ rows "轮前" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr addr⟩
    change n.node ∈ [row "轮前" 0] at found
    obtain ⟨env,g,out,_,entry,test,land⟩ := Agree.taken_exit exec
    rw [List.mem_singleton.mp found] at entry test land
    rw [tail] at land
    change (g,out) ∈ [(Flow.hand,Flow.jump "手下初区"),
      (both (no Flow.hand) Flow.needDraw,Flow.jump "字母"),
      (both (no Flow.hand) (no Flow.needDraw),Flow.jump "商议")] at entry
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at entry
    rcases entry with ⟨_,rfl⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inr (.inr (.inl (Except.ok.inj land).symm))
    · exact False.elim (hand_guard init reach hand _ (checked_both test).1)
    · exact False.elim (hand_guard init reach hand _ (checked_both test).1)
  · exact False.elim (site (here select).1)
  · have keep := List.all_eq_true.mp writer _ mem
    simp [site] at keep
    exact .inr (.inr (.inr ⟨z,hz,(untouched (k:="henchman") exec (by simpa using keep)).trans read⟩))

theorem reachable {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (hand : V.key "卡" "手下" ∈ Invariant.names s.now) : legal s := by
  induction reach with
  | initial => exact .inl (Finale.initial_control init).2
  | extend prior edge ih =>
    have fixed := Invariant.write_locked (p := program)
      (Invariant.no_config_write _ _ "roster" (by decide)) edge
    rw [Invariant.names,Invariant.items,fixed] at hand
    exact evolve init prior edge hand (ih hand)

end Henchman

theorem reachable_henchman {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s)
    (atPc : s.pc = pcAt "决战准备" ∨ s.pc = pcAt "复原")
    (hand : V.key "卡" "手下" ∈ Invariant.names s.now) :
    ∃ z ∈ boardNames, s.now.lookup "henchman" = some (.just (.key "区域" z)) := by
  have legal := Henchman.reachable init reachable hand
  rcases atPc with h|h <;> rw [Henchman.legal,h] at legal <;>
    simp [pcAt] at legal <;> exact legal

end Rule.Ledger
