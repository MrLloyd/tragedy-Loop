import Rules.EventKeyGraph

namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 1100000

def completer := pureDef "G7.完成死亡" Death.bagTy Friendly.finishDeaths
def completeLib := suffix Round.program.library completer.key
theorem completion_link :
    locate completer.key Round.program.library = some (completer,completeLib) := rfl

theorem completion_tagged {s env ids count out}
    (data : Frozen s ids count) (run : eval Round.program.library s env completion = .ok out) :
    Tagged (.n (fresh ids count)) stampPath out := by
  obtain ⟨_,_,body⟩ := Event.Bound.call_result completion_link run
  exact current_tagged data (by decide +kernel) body

theorem from_single {s u n l env}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (w : has n.node "serial" Stock.nowId = true)
    (rows : n.node.effect.patch.any (fun p =>
      p.1 == "deathRequests" && (sameE p.2 completion || inspect currentLeaf p.2 stampPath)) = true) :
    Associated u := by
  obtain ⟨mid,ids,_,d⟩ := layer full m run bound (Agree.containsWrite_mem w)
  obtain ⟨_,serial,stamp⟩ := d.after _ _ (Agree.containsWrite_mem w)
  rw [fresh_exact d.frozen] at serial
  cases serial
  obtain ⟨⟨k,x⟩,mem,h⟩ := List.any_eq_true.mp rows
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,options⟩ := h
  obtain ⟨_,e,here⟩ := d.after _ _ mem
  apply associated here (P := (· = V.n (fresh ids s.log.length)))
  · rcases options with done|sh
    · rw [sameE_eq done] at e
      exact completion_tagged d.frozen e
    · exact current_tagged d.frozen sh e
  · intro a eq;right;rw [nat,stamp];exact eq

theorem from_dusk {s u n l env}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (w : has n.node "sources" dusk = true)
    (q : has n.node "deathRequests" duskRequests = true) : Associated u := by
  obtain ⟨mid,ids,_,d⟩ := layer full m run bound (Agree.containsWrite_mem w)
  obtain ⟨_,idList,stamp⟩ := d.after _ _ (Agree.containsWrite_mem w)
  obtain ⟨_,bag,look⟩ := d.after _ _ (Agree.containsWrite_mem q)
  obtain ⟨width,rfl,tag⟩ := dusk_pair d.frozen bag idList
  apply associated look tag
  intro a h
  left;rw [items,stamp];exact h

theorem from_event {s u n l env i}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (key : n.node.key = Event.address "七段" i) (hi : i < Event.stageCount)
    (loaded : Loaded s i) : Associated u := by
  obtain ⟨_,patch,q,pre,pick⟩ := choice_data m key hi
  have idsWrite : ("sources",Event.ids) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨10,rfl⟩
  have deathWrite : ("deathRequests",Event.allDeaths Event.chosenItems) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩
  obtain ⟨mid,ids,prep,d⟩ := layer full m run bound idsWrite
  obtain ⟨_,old,cells,rfl,_⟩ := loaded
  obtain ⟨_,idList,stamp⟩ := d.after _ _ idsWrite
  obtain ⟨_,bag,look⟩ := d.after _ _ deathWrite
  have untouched : prior n.node "eventTracks" = true := by rw [prior,pre];rfl
  have readTracks := fields d.toRead tracks_granted untouched old
  rw [event_ids d.frozen readTracks] at idList
  cases idList
  have selected : ("eventSelected",q) ∈ n.node.effect.pre := by rw [pre];exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,mem⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) d.first selected
  have chosen : (view mid).now.lookup "eventSelected" = some parts := by
    rw [view,restrict,visible_lookup selected_granted]
    exact install_present d.installed mem
  rw [actual_view m] at usedAt
  have prior : Frozen (view (snapshot s)) ids s.log.length := by
    obtain ⟨ids',held,read⟩ := available full source_visible.1 source_visible.2.1
    have eq : ids'.map V.n = ids.map V.n := by
      rw [← d.book,items,show s.now.lookup "used" = _ from held];rfl
    have same : ids' = ids := (List.map_inj_right (fun _ _ h => V.n.inj h)).mp eq
    subst ids'
    rw [snapshot,List.length_map] at read
    exact read
  have initial : (view (snapshot s)).now.lookup "eventTracks" =
      some (.many .seq Event.planT cells) := by
    rw [view,restrict,visible_lookup tracks_granted];exact old
  have good := choice_tagged prior initial pick usedAt
  have tag := requests_tagged good (Deal.Evidence.field_now chosen) bag
  apply associated look tag
  intro a h;left;rw [items,stamp];exact h

end Rule.Source
