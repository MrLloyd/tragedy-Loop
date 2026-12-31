import Protagonist.ModuleRoundMenu

/-! 复原时把全部旧附着转为库存；提交时按真实选择追加卡附着。
    库存重数保留在原值中，不混入公开计数。 -/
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
open Real Rule.Death
variable {y w : State} {k : String}
variable {xs : List String} {val out : V}


def inventory (n : Nat) := List.replicate n (V.key "位置" "库存")
def placesOf (xs : List V) := V.many .seq placeT xs
def basePlaces (n : Nat) (pick : Option String) := inventory n ++ locationsOf pick

theorem reset_attach (init : Flow.beginGame program extra j = .ok root)
    (reset : Passed root s u "复原") :
    ∃ size, u.now.lookup "attached" = some (placesOf (inventory size)) := by
  let clear := E.bin .replicate (f "attached").size (pos "库存")
  have graph : program.nodes.all fun n => n.key != "复原" ||
      (Agree.containsWrite n.effect.pre "attached" (expr "G5.清附着") &&
        !(n.effect.patch.map Prod.fst).contains "attached") := by decide +kernel
  obtain ⟨_,_,_,_,_,leg,name⟩ := reset.leg init
  have processed := List.all_eq_true.mp graph _ leg.mem
  simp only [name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem] at processed
  obtain ⟨_,_,run,put⟩ := pre_lookup leg.run (Agree.containsWrite_mem processed.1)
    (by simpa using processed.2)
  have link : Linked program.library "G5.清附着" "_单位" clear := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call link] at run
  obtain ⟨n,_,_,elem,done⟩ := Event.Bound.bin_result run
  rw [pos,E.key,eval.eq_1] at elem
  cases elem
  cases n <;> try contradiction
  cases done
  exact ⟨_,put⟩

theorem pending (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) (first : Passed root u y "轮初强制") :
    ∃ pick, Chosen g e pick ∧ y.now.lookup "attachment" = some (placesOf (locationsOf pick)) := by
  obtain ⟨_,inputs⟩ := open_inputs dec init b
  obtain ⟨prev,n,_,_,act,key⟩ := first
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 prev
  have rows : n.node ∈ Rule.Progress.rows "轮初强制" := List.mem_filter.mpr ⟨leg.mem,beq_iff_eq.mpr key⟩
  change n.node ∈ [Rule.Progress.row "轮初强制" 0,Rule.Progress.row "轮初强制" 1] at rows
  rcases List.mem_cons.mp rows with left|right
  · have active := leg.active
    rw [Progress.view,Rule.Source.actual_view leg.mem,left] at active
    have off := inputs.auto active
    obtain ⟨_,run,put⟩ := leg.write (k:="attachment") (x := .empty .seq placeT)
      (by rw [left];decide +kernel)
    rw [E.empty,eval.eq_1] at run;cases run
    exact ⟨none,by simp [Chosen,off],put⟩
  have row := List.mem_singleton.mp right
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
  obtain ⟨_,_,_,run,has,bound⟩ := Notice.selected act.norm h act.lab
    (who:=History.author) (menu:=startingMenu) (by rw [row];rfl)
  obtain ⟨_,_,target,rfl,selected,allows⟩ := inputs.selection run has
  obtain ⟨_,bound',same⟩ := h.values
  cases Except.ok.inj (bound'.symm.trans leg.bound)
  obtain ⟨_,read,put⟩ := leg.write (k:="attachment") (x:=pendingHost) (by rw [row];decide +kernel)
  rw [Progress.view,Rule.Source.actual_view leg.mem,←same,bound,inputs.request allows selected] at read
  cases read
  exact ⟨target,selected,put⟩

theorem append_places (init : Flow.beginGame program extra j = .ok root)
    (step : Passed root s t k) (which : k ∈ ["轮初提交","轮初附身提交"])
    {xs ys : List V}
    (fromOld : s.now.lookup "attached" = some (placesOf xs))
    (fromNew : s.now.lookup "attachment" = some (placesOf ys)) :
    t.now.lookup "attached" = some (placesOf (xs ++ ys)) := by
  have graph : program.nodes.all fun n => !["轮初提交","轮初附身提交"].contains n.key ||
      singleWrite n "attached" ((f "attached").cat (f "attachment")) := by decide +kernel
  obtain ⟨_,_,_,_,_,leg,key⟩ := step.leg init
  have ok := List.all_eq_true.mp graph _ leg.mem
  rw [key,List.contains_iff_mem.mpr which,Bool.not_true,Bool.false_or] at ok
  obtain ⟨_,result,put⟩ := leg.write ok
  have old : (Rule.Source.view (snapshot s)).now.lookup "attached" = some (placesOf xs) :=
    (visible_lookup (by rfl) _).trans fromOld
  have new : (Rule.Source.view (snapshot s)).now.lookup "attachment" = some (placesOf ys) :=
    (visible_lookup (by rfl) _).trans fromNew
  rw [Progress.view,Rule.Source.actual_view leg.mem,E.cat,eval_at_bin _ (field_now old) (field_now new)] at result
  cases result
  exact put

theorem initial_places (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) (first : Passed root u y "轮初强制") (second : Passed root y w "轮初提交") :
    ∃ size pick, Chosen g e pick ∧ w.now.lookup "attached" = some (placesOf (basePlaces size pick)) := by
  obtain ⟨size,start⟩ := reset_attach init.1 b.reset
  obtain ⟨pick,chosen,new⟩ := pending dec init b first
  have same := first.eq init.1 "attached" (by decide +kernel)
  exact ⟨size,pick,chosen,append_places init.1 second (by decide) (same.trans start) new⟩

end Joint.ModuleSupport.Delta.StartRound
