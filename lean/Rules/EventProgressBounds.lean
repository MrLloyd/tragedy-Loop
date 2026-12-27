import Rules.EventProgressTrack

namespace Rule.Event.Evidence
open Casting Space.Cost Space.Safety Machine

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

theorem initial_field {c first k v}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (absent : k ∉ Casting.layout.map Prod.fst)
    (locked : allow Round.program.schema 0 k = none)
    (seed : (Flow.seed ++ Round.extra).lookup k = some v) :
    first.now.lookup k = some v := by
  unfold Flow.beginGame at init
  obtain ⟨r,legal,init⟩ := ok_bind init
  obtain ⟨_,_,init⟩ := ok_bind init
  obtain ⟨_,installed,init⟩ := ok_bind init
  cases init
  have shape := ((Casting.legal_iff c r).mp legal).2.1
  simp only [Casting.compatibleRow,Bool.and_eq_true,beq_iff_eq] at shape
  rw [← shape.1] at absent
  simp only [List.map_map,Function.comp_def] at absent
  have noK : r.lookup k = none := by
    rw [List.lookup_eq_none_iff]
    intro p h
    simp only [bne_iff_ne]
    intro eq
    exact absent (List.mem_map.mpr ⟨p,h,eq.symm⟩)
  refine ((install_frame installed).2.2 k (.inr locked)).trans ?_
  change (r ++ Flow.seed ++ Round.extra).lookup k = _
  rw [List.append_assoc,List.lookup_append,noK,seed];rfl

theorem pre_lookup {p s n l u k x} (run : execute p s n l = .ok u)
    (before : (k,x) ∈ n.node.effect.pre)
    (noAfter : k ∉ n.node.effect.patch.map Prod.fst) :
    ∃ env v, eval p.library (restrict p.schema n.node.point (snapshot s)) env x = .ok v ∧
      u.now.lookup k = some v := by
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
  obtain ⟨v,e,hit⟩ := written_eval (p := p) (s := snapshot s) (n := n.node)
    (env := raw ++ n.env) pre before
  have b := writes_names (p := p) (s := mid) (n := n.node) (env := raw ++ n.env) post
  exact ⟨_,v,e,((install_frame two).2.2 k (.inl (by rw [b]; exact noAfter))).trans
    (install_present one hit)⟩

def preReset (n : Node) (k : String) (v : V) :=
  Agree.containsWrite n.effect.pre k (.lit v) && !(n.effect.patch.map Prod.fst).contains k

theorem cleared {p s n l u k v} (run : execute p s n l = .ok u)
    (pre : preReset n.node k v = true) : u.now.lookup k = some v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨_,_,e,r⟩ := pre_lookup run (Agree.containsWrite_mem a) (by simpa using b)
  rw [eval.eq_1] at e
  cases e
  exact r

theorem same_field {p s n l u k} (run : execute p s n l = .ok u)
    (fixed : frame n.node k = true) : u.now.lookup k = s.now.lookup k :=
  untouched run (by simpa [frame] using fixed)

theorem loaded_bounds {s i} (loaded : Loaded s i) : Invariant.StageBounds s.now := by
  obtain ⟨_,look,ys,rfl,all⟩ := loaded
  intro track ht ss shape stage he
  simp only [Invariant.items,look] at ht
  obtain ⟨xs,rfl,_,ok⟩ := all track ht
  cases shape
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  rcases ok x hx with ⟨⟨k,title,limit⟩,row,eq,small⟩ | rfl
  · exact .inl ⟨k,title,limit,x.2,row,small,by simp [stageV,codeV,eq]⟩
  · exact .inr rfl

def blankTracks := V.many .seq planT []
def trackShape (n : Node) :=
  frame n "eventTracks" || preReset n "eventTracks" blankTracks ||
    ((n.key == "七事件" && n.point == 301) || n.key == "七调用") ||
    ((List.range stageCount).any fun i => n.key == address "七段" i)

theorem track_shapes : Round.program.nodes.all trackShape = true := by decide +kernel

theorem pc_key {c first s n}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (prev : Reach Round.program first s)
    (norm : normalize Round.program s = .ok (some n)) : s.pc = pcAt n.node.key := by
  obtain ⟨f,source,_,eq,_,_⟩ := normalized_offer norm
  obtain ⟨_,tape⟩ := Invariant.reachable_layout init prev
  rcases tape_plain Finale.round_flat tape with ⟨key,here⟩|⟨_,_,finish⟩
  · rw [here] at source
    unfold pcAt at source
    have name := Control.Work.run.inj (Control.Cursor.live.inj source).1
    rw [eq,← name]
    exact here
  · rw [finish] at source; contradiction

theorem reachable_segments {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Invariant.StageBounds s.now := by
  induction reachable with
  | initial =>
    have seed : first.now.lookup "eventTracks" = some blankTracks :=
      initial_field init (by decide) (by decide +kernel) rfl
    simp [Invariant.StageBounds,Invariant.items,seed,blankTracks]
  | @extend s u l prev edge ih =>
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    have shape := List.all_eq_true.mp track_shapes n.node mem
    simp only [trackShape,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      List.mem_range] at shape
    rcases shape with ((fix|reset)|start)|⟨i,hi,key⟩
    · simpa only [Invariant.StageBounds,Invariant.items,same_field exec fix] using ih
    · simp [Invariant.StageBounds,Invariant.items,cleared exec reset,blankTracks]
    · exact loaded_bounds (opening_budget exec mem start)
    · have old := reachable_bound init prev _ (pc_key init prev norm)
      rw [key,(visits i hi).1] at old
      exact loaded_bounds (advance_budget exec mem key hi old).1

end Rule.Event.Evidence
