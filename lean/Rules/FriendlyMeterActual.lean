import Rules.FriendlyMeter
namespace Rule.Friendly.Evidence.Meter
open Space Safety Cost Machine Casting Round Deal
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem installed {n : Node} {s t env} {patch : Flow.Patch} {vals}
    (member : n ∈ program.nodes)
    (part : patch ⊆ n.effect.pre ++ n.effect.patch)
    (run : writesAt program n s env patch = .ok vals)
    (put : install program.schema n.point s vals = .ok t)
    (prev : WM s.now → Present s.now) : WM t.now → Present t.now := by
  have cont := List.all_eq_true.mp nodes n member
  simp only [safeAt,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at cont
  have eq := writes_names (p := program) (n := n) (s := s) (env := env) run
  intro next
  have moduleKeep : "m" ∉ vals.map Prod.fst := by
    rw [eq]
    intro h
    obtain ⟨y,m,e⟩ := List.mem_map.mp h
    have safe := List.all_eq_true.mp cont.1 _ (part m)
    simp [checkedEntry,e] at safe
  have wm : WM s.now := ((install_frame put).2.2 "m" (.inl moduleKeep)).symm.trans next
  obtain ⟨old,has⟩ := prev wm
  by_cases w : "meter" ∈ patch.map Prod.fst
  · obtain ⟨⟨_,e⟩,m,eq⟩ := List.mem_map.mp w
    simp only at eq
    subst_vars
    have h := part m
    have test := List.all_eq_true.mp cont.1 _ h
    simp [checkedEntry] at test
    have pt := cont.2.resolve_left (fun no => Bool.false_ne_true (no.symm.trans
      (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_,h,rfl⟩))))
    have read := List.all_eq_true.mp grants _ pt
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp read
    obtain ⟨_,mGood⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨_,vGood⟩ := Option.isSome_iff_exists.mp b
    obtain ⟨value,code,present⟩ := written_eval (p := program) (n := n) (s := s) (env := env) run m
    obtain ⟨x,just⟩ := eval_meter (s := restrict program.schema n.point s)
      ((visible_lookup mGood s.now).trans wm) ⟨old,(visible_lookup vGood s.now).trans has⟩ test code
    exact ⟨x,(install_present put present).trans (congrArg some just)⟩
  · exact ⟨old,((install_frame put).2.2 "meter" (.inl (by rw [eq]; exact w))).trans has⟩

theorem after {s} {n : Normal} {l u} (member : n.node ∈ program.nodes)
    (run : execute program s n l = .ok u) (old : HasMeter s) : HasMeter u := by
  unfold execute at run
  obtain ⟨raw,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  unfold executePatch at patch
  obtain ⟨_,pre,patch⟩ := ok_bind patch
  obtain ⟨mid,one,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,post,patch⟩ := ok_bind patch
  obtain ⟨_,two,patch⟩ := ok_bind patch
  cases patch
  have start := installed (s := snapshot s) (env := raw ++ n.env) member
    (fun _ m => List.mem_append_left _ m) pre one old
  exact installed (s := mid) (env := raw ++ n.env) member
    (fun _ m => List.mem_append_right _ m) post two start

theorem init_site : locate "G5.初槽" program.library =
    some (pureDef "G5.初槽" (.opt .nat) initialMeter,rest program.library "G5.初槽") := by rfl

theorem original {c first} (init : Flow.beginGame program Round.extra c = .ok first) :
    HasMeter first := by
  unfold Flow.beginGame at init
  obtain ⟨r,_,init⟩ := ok_bind init
  obtain ⟨vals,writes,init⟩ := ok_bind init
  obtain ⟨out,put,init⟩ := ok_bind init
  cases init
  rw [initialWrites,List.mapM_cons] at writes
  obtain ⟨_,ready,writes⟩ := ok_bind writes
  obtain ⟨_,_,writes⟩ := ok_bind writes
  cases writes
  obtain ⟨_,_,ready⟩ := ok_bind ready
  obtain ⟨v,e,d⟩ := ok_bind ready
  cases d
  obtain ⟨_,_,formed⟩ := extracted init_site e
  intro wm
  have keep : allow program.schema 0 "m" = none := by decide +kernel
  have see : grant program.schema 0 .now "m" = some scopeT := by decide +kernel
  have old : WM (r ++ Flow.seed ++ Round.extra) :=
    ((install_frame put).2.2 "m" (.inr keep)).symm.trans wm
  have base : WM (restrict program.schema 0 ⟨r ++ Flow.seed ++ Round.extra,r ++ Flow.seed ++ Round.extra,[],[]⟩).now :=
    (visible_lookup see _).trans old
  have eq := initial base formed
  exact ⟨.n 0,(install_present (k := "meter") (value := v) put (List.mem_cons_self ..)).trans
    (congrArg some eq)⟩

theorem reachable_meter {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (path : Reach program first s) : HasMeter s := by
  induction path with
  | initial => exact original init
  | extend _ e ih =>
    obtain ⟨n,norm,_,run⟩ := edge_iff.mp e
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    exact after mem run ih

end Rule.Friendly.Evidence.Meter
