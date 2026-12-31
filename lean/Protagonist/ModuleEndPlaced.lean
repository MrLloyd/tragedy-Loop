import Protagonist.ModuleEndSpecial

/-! 轮初复原通过正式 G5.复原写入的位置必为本轮初区。此处只反查已经
    显示的坐标，不能由没有格推导任一未登场者的制作位置。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace InitialZone
variable {z : String} {snap : Snapshot} {lib : Library} {α : Type}

theorem write_loc : Round.program.nodes.all (fun n =>
    n.key != "复原" || (Agree.containsWrite n.effect.pre "loc" (expr "G5.复原") &&
      !(n.effect.patch.map Prod.fst).contains "loc")) := by decide +kernel

theorem reset_position (h : During root vis.seat t s u pre b tail xs)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : vis.seat ∈ who)
    (seen : (Received u vis.seat).places.lookup a = some z) :
    Chosen g s a z := by
  obtain ⟨_,_,_,_,_,_,leg,_⟩ := h.step.used init.1 h.prev
  have key := same_pc (leg.pc.symm.trans h.beginAt)
  have ok := List.all_eq_true.mp write_loc _ leg.mem
  simp only [key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem] at ok
  obtain ⟨env,val,read,found⟩ := Event.Evidence.pre_lookup leg.run (Agree.containsWrite_mem ok.1) (by simpa using ok.2)
  have link : Linked Round.program.library "G5.复原" "_单位" restoreLoc := ⟨_,_,rfl,rfl,rfl⟩
  rw [Source.actual_view leg.mem,unit_call link] at read
  obtain ⟨_,edge⟩ := h.step.real
  have reach := Reach.extend h.prev edge
  have blank := (Plot.settled_reach Invariant.installed_verify init.1 reach).2.resolve_right
    (by rw [Plot.atSome_iff h.later];decide)
  have pos := ((Sites.reachable init.1 reach seat (intact_origin dec init)).places _ _).mp seen
  obtain ⟨_,_,ys,source,rfl,_,back⟩ := flat_trace read
  simp only [Plot.ShownAt,Plot.shown,Invariant.items,blank,List.isEmpty_nil,↓reduceIte,found] at pos
  have crew : (Source.view (snapshot s)).now.lookup "roster" =
      some (.many .seq castT (d.ns.map (CastStage.card g (d.given g)))) :=
    (visible_lookup (show grant Round.program.schema 310 .now "roster" = some (seqT castT)
      by decide +kernel) _).trans (configured dec init h.prev (k := "roster") (by decide))
  rw [roster,field_now crew] at source
  cases source
  obtain ⟨x,inSet,vs,⟨prev,kind,ty,run⟩,here⟩ := back _ pos
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp inSet
  obtain ⟨p,_,known⟩ := chosen dec init h.prev h.beginAt mem
  rcases or_cond run with ⟨_,run⟩|⟨_,run⟩
  · have typed : (Source.view (snapshot s)).now.lookup "henchman" = s.now.lookup "henchman" :=
      visible_lookup (show grant Round.program.schema 310 .now "henchman" = some (.opt areaT)
        by decide +kernel) _
    suffices a = w ∧ z = p by
      obtain ⟨rfl,rfl⟩ := this
      exact known
    unfold Chosen at known
    split at known
    · rename_i hand
      subst w
      simp [CastStage.card,Casting.card,area,E.one,E.key,E.first,E.second,E.eq,E.pair,v,
        castOrigin,Casting.get,eval.eq_6,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,
        field_now (typed.trans known),need,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Binary.apply,Unary.apply,V.pack,arrange] at run
      obtain ⟨_,_,eq⟩ := run
      simpa [← eq] using here
    · rename_i other
      simp [CastStage.card,Casting.card,area,E.one,E.key,E.first,E.second,E.eq,E.pair,v,
        castOrigin,Casting.get,eval.eq_6,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,
        other,known,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,
        V.pack,arrange] at run
      obtain ⟨_,_,eq⟩ := run
      simpa [← eq] using here
  · rw [E.empty,eval.eq_1] at run
    cases run
    contradiction

end InitialZone

end Joint.ModuleSupport.Delta
