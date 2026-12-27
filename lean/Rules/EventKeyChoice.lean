import Rules.EventKeyProduct
import Rules.EventProgressIsolate

namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

theorem ordinary_tagged {s ids n cells env q xs}
    (data : Frozen s ids n) (held : s.now.lookup "eventTracks" = some (.many .seq Event.planT cells))
    (pick : q = Joint.first Event.impactT Event.all ∨ q = Event.selectedItems)
    (selected : eval Round.program.library s env q = .ok xs) :
    InPath (generated ids n cells.length) groupPath xs := by
  rcases event_pick pick selected with rfl|⟨_,table,m⟩
  · rintro x ⟨_,_,_,eq,h⟩
    cases eq; contradiction
  change eval Round.program.library s env (expr "G8.组合") = _ at table
  rw [expr,eval.eq_9,actual_table] at table
  obtain ⟨a,_,run⟩ := ok_bind table
  change eval eventLib s [("_单位",a)] Event.table.body = _ at run
  unfold Event.table pureDef at run
  obtain ⟨_,_,source,seen,_⟩ := kept run m
  exact product_tagged (factors := strata) (fun _ r => group_tagged data held r) source xs seen

theorem isolated_tagged {lib s env xs} (P : V → Prop)
    (selected : eval lib s env Event.isolationChoice = .ok xs) :
    InPath P groupPath xs := by
  rw [Event.isolationChoice,eval.eq_7] at selected
  obtain ⟨table,_,row⟩ := ok_bind selected
  change eval lib s (("已选路径",table)::env)
    (collect "各自" Event.othersByActor Event.partT Event.Routes.item) = _ at row
  have checked : inspect (fun _ _ => false) Event.Routes.item componentPath = true := by decide +kernel
  obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected row
  rintro part ⟨_,_,_,eq,hit⟩
  cases eq
  obtain ⟨_,_,_,item⟩ := back part hit
  refine inspect_ok (valid := fun _ => True) ?_ ?_ checked trivial item
  · intros; trivial
  · intros; contradiction

theorem choice_tagged {s ids n cells env q xs}
    (data : Frozen s ids n) (held : s.now.lookup "eventTracks" = some (.many .seq Event.planT cells))
    (pick : Event.Evidence.Pick q) (selected : eval Round.program.library s env q = .ok xs) :
    InPath (generated ids n cells.length) groupPath xs := by
  rcases pick with offered | rfl
  · exact ordinary_tagged data held offered selected
  · exact isolated_tagged _ selected

def payloadPath : List Way := [.right,.right,.right,.left,.each,.left]

theorem payload_tagged {lib s env xs src out P}
    (good : InPath P groupPath xs) (held : eval lib s env src = .ok xs)
    (run : eval lib s env (Joint.payloads Event.impactT src) = .ok out) :
    InPath P (.each::payloadPath) out := by
  obtain ⟨_,_,_,e,rfl,back⟩ := Event.Routes.each_collected run
  cases Except.ok.inj (held.symm.trans e)
  rintro x ⟨_,_,_,eq,m⟩
  cases eq
  obtain ⟨part,h,_,p⟩ := back x m
  have key := good part ⟨_,_,_,rfl,h⟩
  rw [E.second,eval.eq_4,v,eval.eq_2] at p
  change Unary.apply .snd part = _ at p
  cases part <;> try contradiction
  cases p
  exact key _ _ rfl

theorem requests_tagged {lib s env xs src out P}
    (good : InPath P groupPath xs) (held : eval lib s env src = .ok xs)
    (run : eval lib s env (Event.allDeaths (Joint.payloads Event.impactT src)) = .ok out) :
    InPath P stampPath out := by
  rw [Event.allDeaths,eval.eq_8] at run
  obtain ⟨_,parts,r⟩ := ok_bind run
  split at r <;> try contradiction
  obtain ⟨_,ini,loop⟩ := ok_bind r
  refine accumulates (InPath P stampPath) ?_ loop ?_
  · rw [Death.empty,E.empty,eval.eq_1] at ini
    cases ini
    rintro x ⟨_,_,_,eq,h⟩
    cases eq; contradiction
  intro before payload after inside old append x m
  rcases from_cat append m with ⟨_,e,h⟩|⟨requests,e,h⟩
  · rw [v,eval.eq_2] at e
    cases e
    exact old x h
  have key := payload_tagged good held parts payload ⟨_,_,_,rfl,inside⟩
  change eval _ _ _ (v "并死").second.second.second.first = _ at e
  have tagged : InPath P stampPath requests := by
    refine unleft ?_ e
    intro _ x1; refine unright ?_ x1
    intro _ x2; refine unright ?_ x2
    intro _ x3; refine unright ?_ x3
    intro _ read
    rw [v,eval.eq_2] at read; cases read
    exact key
  exact tagged x h

end Rule.Source
