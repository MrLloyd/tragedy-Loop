import Rules.ProgressRevisitOffer

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


theorem lookup_label {lib s x initial result all} {xs : List V}
    (contained : xs ⊆ all)
    (present : V.pair x initial ∈ all ∨ ∃ v, V.pair x v ∈ xs)
    (run : xs.foldlM (moveLookup lib s [("输入",x)]) initial = .ok result) :
    V.pair x result ∈ all := by
  induction xs generalizing initial with
  | nil =>
    cases run
    exact present.resolve_right (by simp)
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,step,tail⟩ := ok_bind run
    apply ih (fun _ q => contained (List.mem_cons_of_mem _ q)) _ tail
    rcases Rule.Progress.or_cond step with ⟨yes,hit⟩|⟨no,keep⟩
    · obtain ⟨_,selected,same⟩ := Rule.Progress.equal_values yes
      simp [Flow.x,v,eval.eq_2,List.lookup_cons,need] at same
      cases same
      simp [E.first,E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind]
        at selected hit
      cases a <;> try contradiction
      cases selected
      cases hit
      exact .inl (contained (List.mem_cons_self ..))
    · simp [v,eval.eq_2,List.lookup_cons,need] at keep
      cases keep
      rcases present with seen|⟨v,mem⟩
      · exact .inl seen
      rcases List.mem_cons.mp mem with rfl|rest
      · simp [Flow.x,E.eq,E.first,Casting.v,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,
          need,Bind.bind,Except.bind,Binary.apply,Unary.apply] at no
      · exact .inr ⟨v,rest⟩

def fiveQ := regular (seat "J")
def fiveArg := V.pair (.key "席" "J") (.null keyT)

theorem labelled_five {s x output}
    (menu : eval program.library s [] (endOption.cat (actMenu.cat fiveMenu)) = .ok output)
    (seen : Has x output)
    (label : eval program.library s [("输入",x)] Round.isFriend = .ok (.b true)) :
    ∃ rows payload, eval program.library s [] (offeredRows fiveQ) = .ok rows ∧
      Has (.pair x payload) rows := by
  change eval _ _ _ (Rule.Progress.tagExpr "友好") = _ at label
  rcases Agree.from_cat menu seen with ⟨_,l,lh⟩|⟨out,r,rh⟩
  · rw [Rule.Progress.tag_value (Rule.Progress.end_label l lh)] at label
    simp at label
  rcases Agree.from_cat r rh with ⟨_,hit,m⟩|⟨_,hit,m⟩
  · rw [Rule.Progress.tag_value (Rule.Progress.acts_label hit m)] at label
    simp at label
  obtain ⟨_,_,_,src,eq,_,back⟩ := flat_trace hit
  obtain ⟨_,_,_,e,mem⟩ := m
  rw [eq] at e
  cases e
  obtain ⟨key,member,_,⟨_,_,_,single⟩,h⟩ := back _ mem
  have got := Agree.one_run single (show Has x _ from ⟨_,_,_,rfl,h⟩)
  rw [E.first,eval.eq_4] at got
  obtain ⟨_,a,b⟩ := ok_bind got
  simp [v,eval.eq_2,List.lookup_cons,need] at a
  cases a
  cases key <;> try contradiction
  cases b
  exact ⟨_,_,src,_,_,_,rfl,member⟩

theorem checked_five {s x rows payload output}
    (menu : eval program.library s [] (offeredRows fiveQ) = .ok rows)
    (seen : Has (.pair x payload) rows)
    (used : eval program.library s [("输入",x)] fiveUse = .ok output) :
    eval offersLib s [("使用者及内调",fiveArg)] offered = .ok rows ∧
      Has (.pair x output) rows := by
  have fixed : eval program.library s [("输入",x)] (offeredRows fiveQ) = .ok rows := by
    simpa only [offeredRows,fiveQ,regular,E.pair,seat,E.key,absentKey,eval.eq_9,eval.eq_5,
      eval.eq_1] using menu
  obtain ⟨q,arg,run⟩ := extracted offer_site menu
  rw [fiveQ,regular,E.pair,eval.eq_5,seat,E.key,eval.eq_1,absentKey,eval.eq_1] at arg
  cases arg
  refine ⟨run,?_⟩
  change eval _ _ _ (declaredUse fiveQ Flow.x) = _ at used
  rw [declaredUse,Deal.lookup,eval.eq_8,fixed] at used
  obtain ⟨kind,ty,xs,rfl,mem⟩ := seen
  cases kind <;> try contradiction
  change (eval program.library s [("输入",x)] emptyUse >>= xs.foldlM (moveLookup program.library s [("输入",x)])) =
    .ok output at used
  obtain ⟨_,_,fold⟩ := ok_bind used
  exact ⟨_,_,_,rfl,lookup_label (lib := program.library) (s := s)
    (fun _ p => p) (.inr ⟨payload,mem⟩) fold⟩

def fiveGuard := E.cond Round.isFriend (.un .just fiveUse) (f "activeUse")
theorem five_granted {s m l}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (src : s.pc = pcAt "五任意") (edge : step program s l = .ok m)
    (mid : m.pc = pcAt "拒绝判定") : Granted s m := by
  have row : Rule.Progress.rows "五任意" = [optional.head (by decide)] := rfl
  have card : (optional.head (by decide)).offer =
      .select History.author (endOption.cat (actMenu.cat fiveMenu)) := rfl
  obtain ⟨n,x,u,node,env,tail,exec,bind,menu,has⟩ :=
    Rule.Progress.selected_at verified full src edge row card
  obtain ⟨_,g,out,hit,mem,cond,land⟩ := Agree.taken_exit exec
  rw [bind] at hit
  cases hit
  rw [tail,mid] at land
  have yes : g = Round.isFriend := by
    rw [node] at mem
    rw [show (optional.head (by decide)).effect.exits =
      [(isAct,Flow.jump "任意提交"),(Round.isFriend,fiveJump),
       (both Round.isEnd (empty (.call "LL.验锁" (txt "6"))),Flow.jump "六强制"),
       (both Round.isEnd (no (empty (.call "LL.验锁" (txt "6")))),Flow.jump "六步尾")] by rfl] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e <;> cases e
    · exact False.elim ((by decide : "任意提交" ≠ "拒绝判定") (same_pc (Except.ok.inj land)))
    · rfl
    · exact False.elim ((by decide : "六强制" ≠ "拒绝判定") (same_pc (Except.ok.inj land)))
    · exact False.elim ((by decide : "六步尾" ≠ "拒绝判定") (same_pc (Except.ok.inj land)))
  rw [node,yes,env,List.append_nil] at cond
  obtain ⟨_,_,orig,inside⟩ := labelled_five menu has cond
  have prep : Phase.ready n.node := by rw [node]; decide +kernel
  have write : Agree.containsWrite n.node.effect.patch "activeUse" fiveGuard := by
    rw [node]; decide +kernel
  obtain ⟨_,stage,v,prepare,install,done,look⟩ := commit_lookup exec bind (Agree.containsWrite_mem write)
  let snap := restrict program.schema n.node.point stage
  have fixed : ∀ k, k ≠ "finaleRecords" → snap.now.lookup k =
      (atPoint s (optional.head (by decide)).point).now.lookup k := by
    intro k ne
    rw [← node]
    apply Phase.lifted
    apply (install_frame install).2.2 k
    left
    rw [writes_names (p := program) (n := n.node) (s := snapshot s)
      (env := [("输入",x)] ++ n.env) prepare]
    intro h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact ne (beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp prep).1 _ mem))
  have exactFrame : agree snap (atPoint s (optional.head (by decide)).point) :=
    fun k h => fixed k (fun eq => (by decide : "finaleRecords" ∉ inspected) (eq ▸ h))
  have witness : eval program.library snap [("输入",x)] Round.isFriend = .ok (.b true) := by
    simpa only [Round.isFriend,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
      eval.eq_2,eval.eq_1] using cond
  change eval program.library snap ([("输入",x)] ++ n.env) fiveGuard = .ok v at done
  rw [env,List.append_nil,fiveGuard,Death.eval_cond witness,if_pos rfl,eval.eq_4] at done
  obtain ⟨out,selected,placed⟩ := ok_bind done
  cases placed
  have safe : safeTerm fiveUse := by decide +kernel
  rw [sameEval exactFrame (sameAll exactFrame safeHelpers) safe] at selected
  obtain ⟨rows,issued⟩ := checked_five orig inside selected
  have keys : ["loop","day","phase","friendUses"].all
      (fun k => (grant program.schema 53 .now k).isSome) := by decide +kernel
  refine opportunity verified full (.inl ⟨phase,rfl⟩) ?_ rows issued look
  intro k mem
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp keys k mem)
  exact visible_lookup read _

end Rule.Friendly.Evidence.Gift
