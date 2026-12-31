import Protagonist.ModulePlacedMove
import Protagonist.ModuleListed
import Protagonist.ModuleOriginsNotice

/-! G6 从实际可落卡与同一时刻的表里，推出后手落点的排除资格。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage
set_option maxRecDepth 27000
set_option maxHeartbeats 2800000

variable {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
  {root s t : State} {a : String} {lib : Library} {xs : List Token} {places : List V}

theorem placed_access {pt} (cert : Real.roleKeys.all fun k => (grant program.schema pt .now k).isSome) :
    ∀ k ∈ Real.roleKeys, (view pt s).now.lookup k = s.now.lookup k := by
  intro k h
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp cert k h)
  exact window hit

theorem j_access : Real.roleKeys.all (fun k => (grant program.schema 20 .now k).isSome) := by
  decide +kernel

theorem placed_active (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root s) {env out x}
    (link : Ledger.LiveLink lib)
    (liveRun : eval lib (view 20 s) env live = .ok out)
    (mem : Has x out) : ∃ a, x = .key "卡" a ∧ Real.host a ∈ g.names := by
  have old := Ledger.active_scope init.1 reach (Position.reachable_position init.1 reach)
  have roster := window (s := s) (key := "roster") (pt := 20) (t := .many .seq castT)
    (by decide +kernel)
  have board := old.same roster
    (window (t := .many .seq locT) (by decide +kernel))
    (window (t := .many .seq cardT) (by decide +kernel))
  have listed := Ledger.in_play link board liveRun mem
  obtain ⟨a,_,rfl⟩ := board.crew.listed _ listed
  refine ⟨a,rfl,(original_host dec init reach a).mp ?_⟩
  simpa only [Invariant.entities,Invariant.names,Invariant.items,roster] using listed

theorem on_board {a} (mem : a ∈ boardNames) : a ∉ characterNames := by
  have h : boardNames.all fun k => !characterNames.contains k := by decide +kernel
  simpa using List.all_eq_true.mp h _ mem

def qualify (z : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  Origins.At (exactScope z g d) a fun base =>
    !["狼人","预言家"].contains ((exactScope z g d).dealt p a base)

theorem allowed_spot (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root s) (pc : s.pc = pcAt "后手放置")
    (auth : a ∈ who) (link : Ledger.LiveLink lib)
    (run : eval lib (view 20 s) (ownEnv "J") (targets (v "原主")) =
      .ok (.many .seq placeT places))
    {x : V} (mem : x ∈ places) :
    ∃ k, x = .key "位置" k ∧ (k ∈ characterNames → qualify z g d (Received s a) k) := by
  rw [targets,eval.eq_7] at run
  obtain ⟨busy,_,raw⟩ := ok_bind run
  obtain ⟨rows,_,source,in_rows,_⟩ := Agree.kept raw (x:=x) ⟨_,_,_,rfl,mem⟩
  rcases Agree.from_cat source in_rows with ⟨b,boards,kind,ty,vs,h,holds⟩|⟨b,cards,has⟩
  · rw [allBoards,klist,eval.eq_1] at boards
    cases boards;cases h
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp holds
    exact ⟨_,rfl,fun inside => False.elim (on_board m inside)⟩
  obtain ⟨src,item,prev,vs,alive,in_live,ok,kind,ty,more,eq,h⟩ :=
    Ledger.Power.flat_member cards has
  obtain ⟨k,rfl,owner⟩ := placed_active dec init reach link alive in_live
  have valid := Real.listed dec init owner
  let env : Row := ("可落卡",.key "卡" k)::("累计." ++ "可落卡",prev)::("主人公已占",busy)::ownEnv "J"
  have arg : eval lib (view 20 s) env (v "可落卡") = .ok (.key "卡" k) := by
    rw [v,eval.eq_2];rfl
  have val := Ledger.card_value (by decide) arg valid
  rcases or_cond ok with ⟨test,one⟩|⟨_,empty⟩
  · rw [E.one,eval.eq_4,val] at one
    cases one;cases eq
    obtain rfl := List.mem_singleton.mp h
    refine ⟨k,rfl,fun _ => (Origins.at_slot (Real.cast dec init) owner).mpr ?_⟩
    have table := Real.table_at dec init reach pc (by decide) auth (placed_access j_access)
    have face := table.dealt owner valid (by decide) (by decide) (by decide) arg
    have checked := Rule.Friendly.Evidence.unnot (checked_both test).2
    have whoJ : eval lib (view 20 s) env (isJ (v "原主")) = .ok (.b true) := by
      simp [isJ,E.eq,seat,E.key,v,eval,env,ownEnv,need,List.lookup_cons,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [Death.eval_cond whoJ,if_pos rfl,E.has,eval.eq_5,face,klist,eval.eq_1] at checked
    simp [Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure] at checked
    simpa using checked
  · rw [E.empty,eval.eq_1] at empty
    cases empty;cases eq;contradiction

end Joint.ModuleSupport.Delta
