import Inverse.RecoverPathLabels

namespace Inverse.RecoverPath
open Rule Rule.Machine Rule.Space.Cost

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private def poll := Offer.select History.people (.lit (.many .seq .bit [.b false,.b true]))
private def routes := Flow.fork Flow.x "决战准备" "复原"

private theorem vote_rows :
    ((Round.program.nodes.filter (·.key == "商议")).map fun n => (n.offer,n.effect.exits)) =
      [(poll,routes),(.auto, Flow.next "复原")] := by rfl

private theorem picked (snap : Snapshot) (env : Row) :
    routes.filterM (fun (g,_) => do
      truth (← eval Round.program.library snap (("输入",.b true) :: env) g)) =
      .ok [(Flow.x,Flow.jump "决战准备")] := by
  simp only [routes,Flow.fork,Flow.x,Casting.v,Casting.no,List.filterM,List.filterAuxM,
    eval.eq_2,eval.eq_4,List.lookup_cons,need,beq_self_eq_true,Bind.bind,Except.bind,
    Unary.apply,truth,Pure.pure,Except.pure]
  rfl

private theorem surrender {s t : State} {n : Normal}
    (table : n.node.effect.exits = routes) (tail : n.tail = []) (one : n.binding = .one)
    (edge : execute Round.program s n (vote true) = .ok t) : t.pc = pcAt "决战准备" := by
  unfold execute at edge
  obtain ⟨vs,hvs,edge⟩ := ok_bind edge
  rw [one] at hvs
  cases hvs
  obtain ⟨⟨_,_⟩,_,edge⟩ := ok_bind edge
  obtain ⟨es,hes,edge⟩ := ok_bind edge
  rw [table] at hes
  have h : Except.ok [(Flow.x,Flow.jump "决战准备")] = Except.ok es :=
    (picked _ n.env).symm.trans hes
  cases h
  obtain ⟨out,ho,edge⟩ := ok_bind edge
  cases ho
  obtain ⟨pc,hpc,edge⟩ := ok_bind edge
  rw [tail] at hpc
  cases hpc
  obtain ⟨_,_,edge⟩ := ok_bind edge
  obtain ⟨_,_,edge⟩ := ok_bind edge
  cases edge
  rfl

/-- 若已经抵达复原，就不可能在商议时一致放弃。 -/
theorem vote_label {s t : State} {l : Label} (pc : s.pc = pcAt "商议")
    (edge : step Round.program s l = .ok t) (done : t.pc = pcAt "复原") :
    l = vote false ∨ l = automatic := by
  obtain ⟨n,hn,hk,tail,hl,he,snap,offer⟩ := offered pc edge
  have m : (n.node.offer,n.node.effect.exits) ∈
      ((Round.program.nodes.filter (·.key == "商议")).map fun x => (x.offer,x.effect.exits)) :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hn,beq_iff_eq.mpr hk⟩,rfl⟩
  rw [vote_rows,List.mem_cons,List.mem_singleton] at m
  rcases m with hand|auto
  · obtain ⟨choice,exits⟩ := Prod.mk.inj hand
    rw [choice] at offer
    have ok : bindOffer Round.program.library snap [] poll =
        .ok (.pick heroes,.rows [[.b false],[.b true]],.one) := by
      simp only [poll,bindOffer,History.people,Casting.klist,eval.eq_1]
      rfl
    obtain ⟨got,one⟩ := listed hl offer ok
    change l ∈ [vote false,vote true] at got
    rcases List.mem_cons.mp got with eq|h
    · exact Or.inl eq
    · have htrue := List.mem_singleton.mp h
      rw [htrue] at he
      have bad := (surrender exits tail one he).symm.trans done
      contradiction
  · rw [(Prod.mk.inj auto).1] at offer
    have ok : bindOffer Round.program.library snap [] .auto =
      .ok (.auto,.rows [[]],.none) := rfl
    exact Or.inr (List.mem_singleton.mp (listed hl offer ok).1)

end Inverse.RecoverPath
