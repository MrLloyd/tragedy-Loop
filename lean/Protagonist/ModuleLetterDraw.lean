import Protagonist.ModuleLetterActual
import Protagonist.ModuleFaceLookup

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Casting Rule.Event.Evidence
open Joint.ModuleSupport.Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {j : Lean.Json} {root s t u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {r : Read}

theorem choice {row} (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (draw : n.node.key = "字母")
    (bound : bindValues n.binding l.values = .ok row) :
    ∃ x ∈ Rule.Progress.labels, row = [("输入",x)] := by
  obtain ⟨f,_,m,_,_,offer⟩ := normalized_offer norm
  have only : Rule.Progress.rows "字母" = [Rule.Progress.row "字母" 0] := rfl
  have listed : n.node ∈ Rule.Progress.rows "字母" := List.mem_filter.mpr ⟨m,beq_iff_eq.mpr draw⟩
  rw [only,List.mem_singleton] at listed
  have ask : n.node.offer = .draw (expr "LL.双射") := by rw [listed];rfl
  rw [ask,bindOffer] at offer
  rw [Finale.Answers.unit_eq,draw_labels Invariant.installed_verify] at offer
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at offer
  obtain ⟨vs,m,rfl⟩ := List.mem_map.mp lab
  rw [← offer.2.1] at m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  rw [← offer.2.2] at bound
  cases bound
  exact ⟨_,mem,rfl⟩

def draws := Finale.orders.map fun kv => (V.key "文本" kv.1,Texts kv.2)

theorem unique {k v w} (m : (k,v) ∈ draws) (n : (k,w) ∈ draws) : v = w := by
  have b : Finale.orders.all (fun x => Finale.orders.all (fun y => x.1 != y.1 || x.2 == y.2)) = true := by
    decide +kernel
  obtain ⟨⟨a,x⟩,ax,e⟩ := List.mem_map.mp m
  obtain ⟨⟨c,y⟩,cy,f⟩ := List.mem_map.mp n
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨eq,rfl⟩ := Prod.mk.inj f
  have same : c = a := (V.key.inj eq).2
  have eq' : x = y := by
    simpa [same] using List.all_eq_true.mp (List.all_eq_true.mp b _ ax) _ cy
  exact congrArg Texts eq'

theorem entered {snap x out} (valid : x ∈ Rule.Progress.labels)
    (read : eval Round.program.library snap (("输入",x)::env) (.call "LL.分配" Flow.x) = .ok out) :
    ∃ xs ∈ Finale.orders.map Prod.snd, out = Texts xs := by
  obtain ⟨⟨k,xs⟩,m,rfl⟩ := List.mem_map.mp valid
  have mem : (V.key "文本" k,Texts xs) ∈ draws := List.mem_map.mpr ⟨_,m,rfl⟩
  have link : Linked Round.program.library "LL.分配" "抽取" Finale.drawAssignment :=
    ⟨_,_,rfl,rfl,rfl⟩
  have arg : eval Round.program.library snap (("输入",V.key "文本" k)::env) Flow.x =
      .ok (.key "文本" k) := by rw [Flow.x,v,eval.eq_2];rfl
  obtain ⟨lib,eq⟩ := applied link arg
  rw [eq] at read
  have key : eval lib snap [("抽取",V.key "文本" k)] Finale.draw =
      .ok (.key "文本" k) := by rw [Finale.draw,v,eval.eq_2];rfl
  have rows : eval lib snap [("抽取",V.key "文本" k)] Finale.orderRows =
      .ok (.many .seq (.pair Casting.textT Finale.lettersT) (draws.map Real.encodeRow)) := by
    rw [Finale.orderRows,eval.eq_1];rfl
  have blank : eval lib snap [("抽取",V.key "文本" k)] (.empty .seq Casting.textT) =
      .ok (Texts []) := by rw [E.empty,eval.eq_1];rfl
  have result := Real.lookup_selected (k := "双射行") rows blank (by decide) key (by decide)
    (.inl mem) (fun _ h => unique h mem)
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,Except.ok.inj (read.symm.trans result)⟩

variable {g : E} {out : Machine.Exit}

theorem writes (tr : Transit s t l n env g out)
    (norm : normalize Round.program s = .ok (some n)) (lab : l ∈ n.labels)
    (draw : n.node.key = "字母") : ∃ xs ∈ Finale.orders.map Prod.snd,
      t.now.lookup "letters" = some (Texts xs) := by
  have only : Rule.Progress.rows "字母" = [Rule.Progress.row "字母" 0] := rfl
  have listed : n.node ∈ Rule.Progress.rows "字母" :=
    List.mem_filter.mpr ⟨tr.mem,beq_iff_eq.mpr draw⟩
  rw [only,List.mem_singleton] at listed
  have patch : ("letters",E.call "LL.分配" Flow.x) ∈ n.node.effect.patch := by
    rw [listed];exact List.mem_cons_self ..
  obtain ⟨_,_,_,_,_,value,held⟩ := commit_lookup tr.run tr.bound patch
  obtain ⟨x,m,e⟩ := choice norm lab draw tr.bound
  rw [e,List.cons_append,List.nil_append] at value
  obtain ⟨xs,yes,rfl⟩ := entered m value
  exact ⟨xs,yes,held⟩

end Joint.ModuleSupport.Letters
