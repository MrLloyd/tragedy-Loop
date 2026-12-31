import Protagonist.PlotUnique

/-! 实移公示期间 F4 使用 settledLoc，收束后才读 loc。实移表由 G2.直接生成，
    逐卡保持原来唯一的键。该窗口仅存在于三类原始入边和其逐段地址。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Round Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def awaySites := ["方向提交","五提交"] ++ (List.range Event.stageCount).map (Event.address "七提交")

def directionSites := settledPositions (expr "G6.移动") true
def forceSites := settledPositions (jointMoves (f "jointChoice")) false
  (flat "五项" (f "jointChoice") locT (jointData (v "五项")).second.second.second.first)
def eventSites := settledPositions (Event.allMoves Event.chosenItems) false

def siteWrite (n : Node) (e : E) :=
  Rule.Source.has n "settledLoc" e && Rule.Source.prior n "loc"

def siteEdge : Rule.Space.Cost.Target → Bool
  | .jump k => awaySites.contains k
  | _ => false

def siteShape (n : Node) := (!awaySites.contains n.key && stableField n "settledLoc") ||
  Rule.Source.has n "settledLoc" (E.empty .seq locT) ||
  ((siteWrite n directionSites || siteWrite n forceSites || siteWrite n eventSites) &&
   n.effect.exits.all (fun p => siteEdge (target p.2)))

theorem sitesKnown : program.nodes.all siteShape = true := by decide +kernel

def Settled (s : State) :=
  Invariant.uniqueKeys (Invariant.items s.now "settledLoc") ∧
    (s.now.lookup "settledLoc" = some (.many .seq locT []) ∨ AtSome s awaySites)

theorem projected_unique {s env input how orig out xs}
    (old : s.now.lookup "loc" = some (.many .seq locT xs))
    (single : Invariant.uniqueKeys xs)
    (read : eval program.library s env (settledPositions input how orig) = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧ Invariant.uniqueKeys ys := by
  rw [settledPositions,eval.eq_7] at read
  obtain ⟨_,_,r⟩ := ok_bind read
  rcases Event.Bound.cond_result r with empty | rest
  · rw [E.empty,eval.eq_1] at empty
    cases empty;exact ⟨[],rfl,List.nodup_nil⟩
  rcases Event.Bound.cond_result rest with move | empty
  · have link : locate "G2.直接" program.library = some (Position.direct,Position.directLib) := rfl
    obtain ⟨_,_,dir⟩ := Friendly.Evidence.extracted link move
    change eval _ _ _ (directMove _) = _ at dir
    unfold directMove at dir
    obtain ⟨mid,rfl,same⟩ := Position.map_keys (field_now old) dir (by
      intro x _ tail y row
      obtain ⟨_,_,key,_,rfl⟩ := Agree.pair_run row
      exact Position.first_key key)
    exact ⟨mid,rfl,by rw [Invariant.uniqueKeys,same];exact single⟩
  · rw [E.empty,eval.eq_1] at empty
    cases empty;exact ⟨[],rfl,List.nodup_nil⟩

theorem settled_write {s t l n env g out input how orig}
    (full : Complete program.schema (snapshot s))
    (position : Invariant.Position s.now) (e : Transit s t l n env g out)
    (write : siteWrite n.node (settledPositions input how orig) = true) :
    Invariant.uniqueKeys (Invariant.items t.now "settledLoc") := by
  obtain ⟨has,before⟩ := Bool.and_eq_true_iff.mp write
  obtain ⟨_,_,_,d,value,after⟩ := Rule.Source.committed full e.mem e.run e.bound has
  obtain ⟨_,loc,typed⟩ := state_read full (t:=seqT locT) (pt:=0) (key:="loc") (by decide +kernel)
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  have single := position.single
  rw [Invariant.items,loc] at single
  obtain ⟨_,rfl,keys⟩ := projected_unique
    ((visible_lookup (show grant program.schema 310 .now "loc" = some (seqT locT) by decide +kernel)
      _).trans ((d.priorField _ before).trans loc)) single value
  rw [Invariant.items,after]
  exact keys

theorem settled_reach {c first s} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s) : Settled s := by
  induction reach with
  | initial =>
    have initial : first.now.lookup "settledLoc" = some (.many .seq locT []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    exact ⟨by rw [Invariant.items,initial];exact List.nodup_nil,Or.inl initial⟩
  | @extend s t l prev edge ih =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev edge
    have shape := List.all_eq_true.mp sitesKnown _ e.mem
    simp only [siteShape,Bool.or_eq_true,Bool.and_eq_true] at shape
    have full := (Invariant.reachable_layout init prev).1
    rcases shape with (⟨safe,unchanged⟩ | clear) | ⟨write,paths⟩
    · have before := ih.2.resolve_right (by
        rw [atSome_iff e.pc]
        simpa using safe)
      have same := (e.unchanged unchanged).trans before
      exact ⟨by rw [Invariant.items,same];exact List.nodup_nil,Or.inl same⟩
    · obtain ⟨_,_,_,_,v,after⟩ := Rule.Source.committed full e.mem e.run e.bound clear
      rw [E.empty,eval.eq_1] at v
      cases v
      exact ⟨by rw [Invariant.items,after];exact List.nodup_nil,Or.inl after⟩
    have path : siteEdge (target out) = true := List.all_eq_true.mp paths (g,out) e.entry
    refine ⟨?_,Or.inr ?_⟩
    · have pos := Position.reachable_position init prev
      rcases write with (dir|force)|event
      · exact settled_write full pos e dir
      · exact settled_write full pos e force
      · exact settled_write full pos e event
    · cases addr : target out with
      | jump k =>
        rw [addr] at path
        exact ⟨k,List.contains_iff_mem.mp path,e.link addr⟩
      | _ => rw [addr] at path;cases path

theorem loc_at_commit {c first s} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (pc : s.pc = pcAt "任意提交") : s.now.lookup "settledLoc" = some (.many .seq locT []) :=
  (settled_reach verified init reach).2.resolve_right (by rw [atSome_iff pc];decide)

end Joint.Plot
