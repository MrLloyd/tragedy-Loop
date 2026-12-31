import Protagonist.ModuleIntact
import Protagonist.PlotProjection

/-! 直接实移显示表保持同一组角色键。settledLoc 非空时逐键位置
    可以与 loc 不同，但不能让新人物进入或令原人物消失。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Round Rule.Event.Evidence Joint.Plot
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

theorem stable_move : program.nodes.all (fun n =>
    !(siteWrite n directionSites || siteWrite n forceSites || siteWrite n eventSites) ||
      stableField n "loc") = true := by decide +kernel

theorem direct_keys {s env input how orig out xs}
    (old : s.now.lookup "loc" = some (.many .seq locT xs))
    (read : eval program.library s env (settledPositions input how orig) = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧
      (ys = [] ∨ ys.map Invariant.key = xs.map Invariant.key) := by
  rw [settledPositions,eval.eq_7] at read
  obtain ⟨_,_,r⟩ := ok_bind read
  rcases Event.Bound.cond_result r with empty | rest
  · rw [E.empty,eval.eq_1] at empty
    cases empty;exact ⟨[],rfl,Or.inl rfl⟩
  rcases Event.Bound.cond_result rest with move | empty
  · have link : locate "G2.直接" program.library = some (Position.direct,Position.directLib) := rfl
    obtain ⟨_,_,dir⟩ := Friendly.Evidence.extracted link move
    change eval _ _ _ (directMove _) = _ at dir
    unfold directMove at dir
    obtain ⟨mid,rfl,same⟩ := Position.map_keys (field_now old) dir (by
      intro x _ tail y row
      obtain ⟨_,_,key,_,rfl⟩ := Agree.pair_run row
      exact Position.first_key key)
    exact ⟨mid,rfl,Or.inr same⟩
  · rw [E.empty,eval.eq_1] at empty
    cases empty;exact ⟨[],rfl,Or.inl rfl⟩

theorem moved_keys {s t l n env g out input how orig}
    (full : Complete program.schema (snapshot s))
    (e : Transit s t l n env g out) (locSame : stableField n.node "loc" = true)
    (write : siteWrite n.node (settledPositions input how orig) = true) :
    (shown t.now).map Invariant.key = Invariant.located t.now := by
  obtain ⟨has,before⟩ := Bool.and_eq_true_iff.mp write
  obtain ⟨_,_,_,d,value,after⟩ := Rule.Source.committed full e.mem e.run e.bound has
  obtain ⟨_,loc,typed⟩ := state_read full (t:=seqT locT) (pt:=0) (key:="loc") (by decide +kernel)
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  obtain ⟨ys,rfl,keys⟩ := direct_keys
    ((visible_lookup (show grant program.schema 310 .now "loc" = some (seqT locT) by decide +kernel)
      _).trans ((d.priorField _ before).trans loc)) value
  simp only [Plot.shown,Invariant.located,Invariant.items,after,e.unchanged locSame,loc]
  split
  · rfl
  · exact keys.resolve_left (by intro eq;subst ys;contradiction)

theorem shown_keys {c first s}
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s) :
    (shown s.now).map Invariant.key = Invariant.located s.now := by
  suffices unused : s.now.lookup "settledLoc" = some (.many .seq locT []) ∨
      (shown s.now).map Invariant.key = Invariant.located s.now by
    rcases unused with h|same
    · simp [Plot.shown,Invariant.items,h,Invariant.located]
    · exact same
  cases reach with
  | initial => exact Or.inl (initial_field init (by decide) (by decide +kernel) rfl)
  | @extend s t l prev edge =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have shape := List.all_eq_true.mp sitesKnown _ e.mem
    simp only [siteShape,Bool.or_eq_true,Bool.and_eq_true] at shape
    have full := (Invariant.reachable_layout init prev).1
    rcases shape with (⟨safe,unchanged⟩ | clear) | ⟨write,_⟩
    · have before := (settled_reach Invariant.installed_verify init prev).2.resolve_right (by
        rw [atSome_iff e.pc]
        simpa using safe)
      exact Or.inl ((e.unchanged unchanged).trans before)
    · obtain ⟨_,_,_,_,v,after⟩ := Rule.Source.committed full e.mem e.run e.bound clear
      rw [E.empty,eval.eq_1] at v
      cases v
      exact Or.inl after
    · have stable := List.all_eq_true.mp stable_move _ e.mem
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at stable
      have same := stable.resolve_left (fun ne => ne (by simpa only [Bool.or_eq_true] using write))
      right
      rcases write with (dir|force)|event
      · exact moved_keys full e same dir
      · exact moved_keys full e same force
      · exact moved_keys full e same event

theorem displayed_key {c first s a z}
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (here : ShownAt s.now a z) : V.key "卡" a ∈ Invariant.located s.now := by
  rw [← shown_keys init reach]
  exact List.mem_map.mpr ⟨_,here,rfl⟩

end Joint.ModuleSupport.Delta
