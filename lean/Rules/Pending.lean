import Rules.AgreeHold
import Rules.EventKeyReach

namespace Rule.Agree
open Casting Deal Deal.Evidence Machine Space Space.Cost Space.Safety Round Invariant

theorem submit_pc {lib s env tail out pc} (shape : submits (target out) = true)
    (moved : Machine.transfer lib s env tail out = .ok pc)
    (flat : Space.Cost.Plain pc) : ∃ k ∈ submitKeys, pc = pcAt k := by
  match out with
  | .push (.unit ⟨k,[]⟩) =>
    cases moved
    rcases flat with ⟨_,e⟩ | ⟨_,_,e⟩
    · cases e; exact ⟨_,List.contains_iff_mem.mp shape,rfl⟩
    contradiction
  | .endGame _ | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

theorem propagate {c first s t l} (init : Flow.beginGame program extra c = .ok first)
    (prev : Reach program first s) (edge : step program s l = .ok t) (prior : Agreed s) :
    Agreed t := by
  have next := prev.extend edge
  obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
  obtain ⟨_,_,member,_⟩ := normalized_offer norm
  have ok := List.all_eq_true.mp all_nodes _ member
  simp only [node,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with ((unchanged | ⟨noAfter,zero⟩) | ⟨⟨fixed,write⟩,granted⟩) | exits
  · intro xs read
    exact prior _ ((untouched (k := "moves") exec (by simpa using unchanged)).symm.trans read)
  · obtain ⟨_,_,run,res⟩ := Event.Evidence.pre_lookup exec (containsWrite_mem zero) (by simpa using noAfter)
    rw [noMoves,E.empty,eval.eq_1] at run
    cases run
    intro xs h; rw [res] at h; cases h; simp [Consistent]
  · obtain ⟨⟨k,e⟩,mem,good⟩ := List.any_eq_true.mp write
    have key : k = "moves" := eq_of_beq (Bool.and_eq_true_iff.mp good).1
    subst k
    obtain ⟨env,_,bound,_⟩ := executed_event exec
    obtain ⟨before,mid,u,rows,installed,test,res⟩ := commit_lookup exec bound mem
    intro xs h; rw [res] at h; cases h
    refine simple_ok (Bool.and_eq_true_iff.mp good).2 ?_ test
    obtain ⟨_,allow⟩ := Option.isSome_iff_exists.mp granted
    have keep : mid.now.lookup "moves" = s.now.lookup "moves" := by
      apply (install_frame installed).2.2 _ (.inl ?_)
      rw [writes_names (p := program) (n := n.node) (s := snapshot s) (env := env ++ n.env) rows]
      simpa using fixed
    intro ys look
    rw [restrict,visible_lookup allow,keep] at look
    exact prior ys look
  · obtain ⟨g,out,_,hit,moved⟩ := exit_used exec
    obtain ⟨k,mem,pc⟩ := submit_pc (List.all_eq_true.mp exits (g,out) hit) moved
      (Finale.round_prefix init next).2
    exact committed init next pc mem

theorem every_state {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : Agreed s := by
  induction reach with
  | initial =>
    have start : first.now.lookup "moves" = some (.many .seq locT []) :=
      Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    intro xs h; rw [start] at h; cases h; simp [Consistent]
  | extend prev edge ih => exact propagate init prev edge ih

theorem pending {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : Pending s := by
  refine ⟨Source.reachable_sources init reach,?_,Source.reachable_requests init reach⟩
  have g : grant program.schema 22 .now "moves" = some (seqT locT) := by decide +kernel
  obtain ⟨d,h,ty⟩ := permission g
  obtain ⟨v,k,ok⟩ := (reachable_layout init reach).1.1 _ _ h
  change Ty.many .seq locT = d.ty at ty
  rw [← ty] at ok
  obtain ⟨_,rfl,_⟩ := typed_many ok
  change s.now.lookup _ = _ at k
  change Consistent (items s.now "moves")
  simp only [items,k]
  exact every_state init reach _ k

end Rule.Agree
