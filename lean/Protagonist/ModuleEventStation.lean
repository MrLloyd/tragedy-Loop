import Protagonist.ModuleEventBefore
import Protagonist.ModuleUseStay

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 310 的直接移动与临时展示来自同一字段表达，311 无移动时沿用选参前的位置。 -/

def holdBoard (n : Node) := !selections.contains n.key ||
  (boardKeys.all (fun k => !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains k) &&
    Source.has n "moves" (Event.allMoves Event.chosenItems) &&
    Source.has n "settledLoc" Plot.eventSites)

theorem selection_fields : Round.program.nodes.all holdBoard = true := by decide +kernel

theorem Before.unchanged (h : Before root s t n l env gate dest) :
    ∀ k ∈ boardKeys, t.now.lookup k = s.now.lookup k := by
  have all := List.all_eq_true.mp selection_fields _ h.actual.mem
  rw [holdBoard,List.contains_iff_mem.mpr h.chosen,Bool.not_true,Bool.false_or] at all
  intro k mem
  exact kept_field h.actual.run (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1 _ mem)

theorem Before.no_partial (h : Before root s t n l env gate dest)
    (moves : t.now.lookup "moves" = some (.many .seq locT [])) :
    t.now.lookup "settledLoc" = some (.many .seq locT []) := by
  have all := List.all_eq_true.mp selection_fields _ h.actual.mem
  rw [holdBoard,List.contains_iff_mem.mpr h.chosen,Bool.not_true,Bool.false_or] at all
  obtain ⟨⟨_,mv⟩,st⟩ := (by simpa only [Bool.and_eq_true] using all :
    (_ = true ∧ _ = true) ∧ _ = true)
  obtain ⟨_,_,_,one,two,read,m⟩ := commit_lookup h.actual.run h.actual.bound (containsWrite_mem mv)
  obtain ⟨_,_,_,one',two',res,z⟩ := commit_lookup h.actual.run h.actual.bound (containsWrite_mem st)
  rw [one] at one';cases one'
  rw [two] at two';cases two'
  rw [moves] at m;cases m
  rw [Plot.eventSites,settledPositions,eval.eq_7,read] at res
  have done : ∀ {lib : Library} {sn : Snapshot} {tail : Row} {x y : E},
      eval lib sn (("本批移动",.many .seq locT [])::tail)
        (.cond (Casting.empty (v "本批移动")) x y) =
      eval lib sn (("本批移动",.many .seq locT [])::tail) x := by
    intros
    simp [Casting.empty,E.eq,E.size,E.n,eval.eq_6,eval.eq_5,eval.eq_4,eval.eq_1,v,eval.eq_2,
      need,Bind.bind,Except.bind,Binary.apply,Unary.apply,Pure.pure,Except.pure]
  simp only [Bind.bind,Except.bind,done,E.empty,eval.eq_1] at res
  cases res
  exact z

theorem board_visible (x : Snapshot) :
    ∀ k ∈ boardKeys, (Source.view x).now.lookup k = x.now.lookup k := by
  have allowed : boardKeys.all (fun k => (grant Round.program.schema 310 .now k).isSome) := by decide +kernel
  intro k inside
  obtain ⟨ty,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allowed _ inside)
  exact visible_lookup read _

def submitFields (n : Node) := n.point != 311 ||
  (("moves"::boardKeys).all (prior n) &&
   containsWrite n.effect.pre "frozenDeath" (Casting.expr "G3.冻结死亡") &&
   Source.has n "dead" (Casting.expr "G3.死亡集") &&
   Source.has n "settledLoc" (.empty .seq locT) &&
   (Source.has n "loc" (Event.newLoc Event.automatic) ||
    sameE n.guard (lt (.n 1) Round.following.size)))

theorem submit_checked : Round.program.nodes.all submitFields = true := by decide +kernel

theorem submit_cases (mem : n.node ∈ Round.program.nodes) (pt : n.node.point = 311) :
    ((("moves"::boardKeys).all (prior n.node) = true ∧
      containsWrite n.node.effect.pre "frozenDeath" (Casting.expr "G3.冻结死亡") = true) ∧
       Source.has n.node "dead" (Casting.expr "G3.死亡集") = true) ∧
     Source.has n.node "settledLoc" (.empty .seq locT) = true ∧
     (Source.has n.node "loc" (Event.newLoc Event.automatic) = true ∨
      sameE n.node.guard (lt (.n 1) Round.following.size) = true) := by
  simpa only [submitFields,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
    using List.all_eq_true.mp submit_checked _ mem

open Notice.Use Rule.Friendly.Evidence
variable {row : Row} {p : Panel} {xs : List V}

theorem untouched_location (b : Board r g d row p snap)
    (seen : row.lookup "loc" = some (.many .seq locT xs))
    (moves : snap.now.lookup "moves" = some (.many .seq locT []))
    (call : eval Round.program.library snap env (Event.newLoc Event.automatic) = .ok raw) :
    raw = .many .seq locT xs := by
  obtain ⟨_,arg,body⟩ := extracted Position.move_site call
  obtain ⟨_,_,absent,choice,rfl⟩ := Agree.pair_run arg
  rw [field_now moves] at absent;cases absent
  change eval Round.program.library _ _ firstFollowing = _ at choice
  have immediate : ∃ x, eval Round.program.library snap env Round.following = .ok x := by
    rw [firstFollowing,Casting.get,nth,eval.eq_5,eval.eq_5] at choice
    obtain ⟨_,e,_⟩ := ok_bind choice
    obtain ⟨_,e,_⟩ := ok_bind e
    exact ⟨_,e⟩
  obtain ⟨_,source⟩ := immediate
  rw [no_follower b seen moves source] at source
  rw [firstFollowing,Casting.get,nth,eval.eq_5,eval.eq_5,source,E.n,eval.eq_1,eval.eq_1] at choice
  cases choice
  change eval Position.movesLib _ _ (relocate _ _) = _ at body
  rw [relocate,eval.eq_7] at body
  obtain ⟨_,first,next⟩ := ok_bind body
  obtain ⟨_,moved,dir⟩ := extracted Position.direct_site first
  rw [E.first,eval.eq_4,v,eval.eq_2] at moved
  cases moved
  rw [direct_stays b seen dir] at next
  refine fixed_rows (src:=v "直接移位") (xs:=xs) (t:=locT) (by rw [v,eval.eq_2];rfl) next ?_
  intro a _ vs y action
  rcases Rule.Progress.or_cond action with ⟨bad,_⟩|⟨_,old⟩
  · have never := (and_yes bad).2
    rw [present,E.second,v,eval.eq_4,eval.eq_4,eval.eq_2] at never
    cases never
  · rw [v,eval.eq_2] at old
    exact Except.ok.inj old

theorem moves_read (x : Snapshot) : (Source.view x).now.lookup "moves" = x.now.lookup "moves" :=
  visible_lookup (t := seqT locT) (by decide +kernel) _

theorem origin_board (before : Before root s t sel lbl en gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ Delta.who)
    (x : Snapshot) (same : ∀ k ∈ boardKeys, x.now.lookup k = t.now.lookup k) :
    Board r g d s.now (Delta.Received s a) (Source.view x) := by
  have checks : selections.all (fun k => !beforeReset.contains k && !Plot.awaySites.contains k) :=
    by decide +kernel
  have yes := List.all_eq_true.mp checks _ before.chosen
  simp at yes
  refine board_at dec init before.prev before.actual.pc yes.1 yes.2 seat ?_
  intro k hit
  rw [board_visible _ _ hit,same _ hit,before.unchanged _ hit]

theorem no_shift (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (before : Before root s t sel lbl en gate dest)
    (act : Delta.ActualStep t u n l ms) (pt : n.node.point = 311)
    (moves : t.now.lookup "moves" = some (.many .seq locT [])) :
    u.now.lookup "loc" = s.now.lookup "loc" ∧
    u.now.lookup "settledLoc" = some (.many .seq locT []) := by
  have reach := Reach.extend before.prev before.actual.raw
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨⟨⟨prev,_⟩,_⟩,settled,entry⟩ := submit_cases h.node pt
  obtain ⟨_,write,clr⟩ := Delta.patch_at h act.ran (containsWrite_mem settled)
  rw [E.empty,eval.eq_1] at write;cases write
  refine ⟨?_,clr⟩
  obtain ⟨_,look,ty⟩ := (before.board dec init seat).full "loc" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  rcases entry with first|second
  · obtain ⟨_,run,get⟩ := Delta.patch_at h act.ran (containsWrite_mem first)
    have hold := fun k hk => h.frame (k:=k) (List.all_eq_true.mp prev _ hk)
    rw [untouched_location (origin_board before dec init seat _ (fun k hk => hold k
        (List.mem_cons_of_mem _ hk))) look ((moves_read _).trans
          ((hold _ (List.mem_cons_self ..)).trans moves)) run] at get
    exact get.trans look.symm
  · obtain ⟨_,guard⟩ := Notice.correct_guard init reach act.norm
    rw [sameE_eq second,lt,E.size,eval.eq_5,eval.eq_4,E.n,eval.eq_1] at guard
    obtain ⟨_,_,h⟩ := ok_bind guard
    obtain ⟨_,h,_⟩ := ok_bind h
    obtain ⟨_,run,_⟩ := ok_bind h
    rw [no_follower (origin_board before dec init seat (snapshot t) (fun _ _ => rfl))
      look ((moves_read _).trans moves) run] at run
    rw [run] at guard
    cases guard

end Joint.ModuleSupport.Origin.Track
