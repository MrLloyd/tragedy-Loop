import Protagonist.ModuleUseFollow

/-! 揭示与同身份不移动、不撤附着。即使菜单本有两种跟随入口，
    无移动只能经第一入口。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p : Panel} {r : Row} {xs : List V} {key : Key} {z later ps : V}

def firstFollowing := get (nth Round.following) (.lit (.null cardT))
def fixedMove := withoutFantasy (.call "G2.移位" ((f "moves").pair firstFollowing))

theorem plain_location (b : Board seed g d r p snap)
    (seen : r.lookup "loc" = some (.many .seq locT xs))
    (moves : snap.now.lookup "moves" = some (.many .seq locT []))
    (yes : key ∈ reporters) (got : Stamped snap key z later ps)
    (run : eval Round.program.library snap env fixedMove = .ok raw) :
    raw = .many .seq locT xs := by
  have tag : eval Round.program.library snap env Friendly.active.first = .ok (holder key) := by
    rw [E.first,eval.eq_4,got.active];rfl
  rcases Rule.Progress.or_cond run with ⟨bad,_⟩|⟨_,call⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("幻想",2)) _ yes (approval_key tag bad))
  obtain ⟨_,arg,body⟩ := extracted Position.move_site call
  obtain ⟨_,_,absent,choice,rfl⟩ := Agree.pair_run arg
  rw [field_now moves] at absent;cases absent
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

theorem entry
    (init : Start q (d.json seed g) root) (pre : Reach Round.program root s)
    (norm : normalize Round.program s = .ok (some n)) (point : n.node.point = 203)
    (b : Board seed g d s.now p (Source.view (snapshot s)))
    (moves : s.now.lookup "moves" = some (.many .seq locT [])) :
    n.node = Rule.Progress.row "友好提交" 0 := by
  obtain ⟨_,guard⟩ := correct_guard init pre norm
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  have only : Round.program.nodes.filter (·.point == 203) =
      [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] := rfl
  have pos : n.node ∈ Round.program.nodes.filter (·.point == 203) :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr point⟩
  rw [only,List.mem_cons,List.mem_singleton] at pos
  rcases pos with first|second
  · exact first
  rw [second] at guard
  change eval _ _ _ (lt (.n 1) Round.following.size) = _ at guard
  obtain ⟨_,look,ty⟩ := b.full "loc" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  have permit : grant Round.program.schema 310 .now "moves" = some (seqT locT) := by decide +kernel
  have none : (Source.view (snapshot s)).now.lookup "moves" = some (.many .seq locT []) :=
    (visible_lookup permit _).trans moves
  rw [lt,E.size,eval.eq_5,eval.eq_4,E.n,eval.eq_1] at guard
  obtain ⟨_,_,h⟩ := ok_bind guard
  obtain ⟨_,h,_⟩ := ok_bind h
  obtain ⟨_,follow,_⟩ := ok_bind h
  rw [no_follower b look none follow] at follow
  rw [follow] at guard
  cases guard

end Joint.ModuleSupport.Notice.Use
