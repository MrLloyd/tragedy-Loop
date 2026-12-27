import Rules.ZoneStep
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

theorem safety_step {s u l m xs ys} (full : Complete program.schema (snapshot s))
    (edge : step program s l = .ok u) (mode : s.now.lookup "m" = some m)
    (old : Holds (snapshot s) xs) (new : Holds (snapshot u) ys)
    (h : suit m (xs.map Token.value)) : suit m (ys.map Token.value) := by
  obtain ⟨n,norm,valid,exec⟩ := edge_iff.mp edge
  obtain ⟨_,_,member,_⟩ := normalized_offer norm
  have shape := (actual_shape member).1
  by_cases preserve : writer n.node.key = .unchanged
  · simp only [patchShape,preserve,Bool.not_eq_true'] at shape
    have stable := untouched (k := "zones") exec (by simpa using shape)
    change (snapshot u).now.lookup "zones" = (snapshot s).now.lookup "zones" at stable
    unfold Holds at old new
    rw [new,old] at stable
    rw [(V.many.inj (Option.some.inj stable)).2.2]
    exact h
  by_cases changed : writer n.node.key = .deal ∨ writer n.node.key = .grant ∨
      writer n.node.key = .reveal ∨ writer n.node.key = .clear
  · obtain ⟨_,openLink,recoverLink,grantLink⟩ := wired_calls installed_verify
    rcases changed with kind|kind|kind|kind <;> simp only [patchShape,kind] at shape
    · obtain ⟨fresh,stow⟩ := new_deal full member exec shape mode old new h
      exact ⟨fresh,fun _ m => .inl (stow _ m)⟩
    · obtain ⟨lib,returned⟩ := zone_simple exec shape grantLink new
      have see : grant program.schema 203 .now "zones" = some (.many .seq entryT) := by decide +kernel
      exact h.extend (along_weaken (grant_back (visible_zones old see) returned)
        (fun _ _ x => returned_saved (friend_put x)))
    · obtain ⟨lib,revealed⟩ := zone_simple exec shape openLink new
      have see : grant program.schema 21 .now "zones" = some (.many .seq entryT) := by decide +kernel
      exact h.extend (along_weaken (flipped (visible_zones old see) revealed) (fun _ _ => flipped_saved))
    · obtain ⟨lib,recovered⟩ := zone_simple exec shape recoverLink new
      have see : grant program.schema 32 .now "zones" = some (.many .seq entryT) := by decide +kernel
      exact h.extend (along_weaken (return_along (visible_zones old see) recovered) (fun _ _ => returned_saved))
  exact h.extend (placing full norm valid exec (remaining_play shape preserve changed).1 old new)

theorem reachable_kit {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) :
    ∃ m, s.now.lookup "m" = some m ∧ suit m (items s.now "zones") := by
  induction reach with
  | initial =>
    have empty : first.now.lookup "zones" = some (.many .seq entryT []) :=
      Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    have g : grant program.schema 20 .now "m" = some scopeT := by decide +kernel
    obtain ⟨_,lookup,_⟩ := permission g
    obtain ⟨_,mode,_⟩ := (initial_full init).1 _ _ lookup
    refine ⟨_,mode,?_⟩
    simp only [items,empty]
    exact ⟨kit_empty _ _,by simp⟩
  | @extend s t l prior edge ih =>
    obtain ⟨m,mode,good⟩ := ih
    have full := (reachable_layout init prior).1
    obtain ⟨xs,hx⟩ := actual_zones zones_layout full
    obtain ⟨ys,hy⟩ := actual_zones zones_layout (step_complete full edge)
    have holds := hx
    have new := hy
    change s.now.lookup _ = _ at holds
    change t.now.lookup _ = _ at new
    have stable : t.now.lookup "m" = some m :=
      (write_locked (p := program) (k := "m") (no_config_write _ _ _ (by decide)) edge).trans mode
    refine ⟨m,stable,?_⟩
    simp only [items,holds,new] at good ⊢
    exact safety_step full edge mode hx hy good

theorem reachable_ids {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) :
    uniqueKeys (items s.now "zones") ∧
    ∀ x ∈ items s.now "zones", ∃ i k n, key x = V.pair i (.pair (.key "牌" k) (.n n)) ∧
      i ∈ Invariant.seats ∧ n > 0 ∧ cardKind s.now i k n ∧ physical x := by
  obtain ⟨m,mode,kit,phys⟩ := reachable_kit init reach
  refine ⟨kit.unique,?_⟩
  intro x hx
  obtain ⟨_,_,_,eq,seat,pos,kind⟩ := authorized mode (kit.valid _ (List.mem_map_of_mem hx))
  exact ⟨_,_,_,eq,seat,pos,kind,phys x hx⟩

end Rule.Zone
