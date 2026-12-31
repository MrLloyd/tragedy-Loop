import Protagonist.PlotDeath

/-! FS 身份目录无傀儡授权，也无 AHR.R6 的换算。J 在⑤实际选择的友好能力
    只能经医生或上位存在的独立授权。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round Rule.Event.Evidence
  Rule.Friendly Rule.Friendly.Evidence.Gift
set_option maxRecDepth 26000
set_option maxHeartbeats 2650000

def FSCore (r : Row) := FSSelection r ∧ r.lookup "m" = some (.key "模组" "FS")

def puppetTrait := V.key "特性" "傀儡无视友好"
def NoFlag : V → Prop
  | .many _ _ xs => puppetTrait ∉ xs
  | _ => False

def notPuppet : V → Bool
  | .key k s => k != "特性" || s != "傀儡无视友好"
  | _ => true

def validFlag : V → Bool
  | .pair (.key k m) rest => if k == "模组" && m == "FS" then
      match rest with
      | .pair _ (.pair _ (.pair _ (.many _ _ xs))) => xs.all notPuppet
      | _ => false
    else true
  | _ => true

def guardedFlags : V → Bool
  | .many _ _ xs => xs.all validFlag
  | _ => false

theorem flags : guardedFlags Constants.identities = true := by decide +kernel

theorem checked_flags {x} (seen : Has x Constants.identities) : validFlag x = true := by
  obtain ⟨_,_,_,eq,m⟩ := seen
  have check := flags
  rw [eq] at check
  exact List.all_eq_true.mp check _ m

def fsIds := pureDef "F1.身份" (seqT Constants.identityT)
  (inScope Constants.identities Constants.identityT)
def immunitySite : Formula := ⟨"G7.无视","持卡",cardT,.pair .bit (.pair .bit .bit),immunity (v "持卡")⟩
def giftLib := suffix offersLib immunitySite.key

theorem fs_flag {s env rows x q result}
    (core : FSCore s.now) (ids : eval giftLib s env identities = .ok rows)
    (item : Has x rows) (read : eval giftLib s (("身份项",x)::q) (idTraits (v "身份项")) = .ok result) :
    NoFlag result := by
  have locateId : locate fsIds.key giftLib = some (fsIds,suffix giftLib fsIds.key) := rfl
  obtain ⟨_,_,body⟩ := Event.Bound.call_result locateId ids
  obtain ⟨_,_,raw,seen,test⟩ := Agree.kept body item
  rw [eval.eq_1] at raw
  cases raw
  obtain ⟨_,name,which⟩ := equal_values test
  rw [field_now core.2] at which
  cases which
  have good := checked_flags seen
  rw [E.first,eval.eq_4,v,eval.eq_2] at name
  cases x <;> try contradiction
  cases name
  rename_i tail
  simp only [idTraits,E.second,eval.eq_4,v,eval.eq_2] at read
  cases tail <;> try contradiction
  rename_i value
  cases value <;> try contradiction
  rename_i block
  cases block <;> try contradiction
  cases read
  cases result <;> simp [validFlag] at good
  intro mem
  exact Bool.false_ne_true (good _ mem)

def identityFold := E.fold "身份项" "特性列" identities (.empty .seq traitT)
  (.cond ((idName (v "身份项")).eq (v "所查身份")) (idTraits (v "身份项")) (v "特性列"))

theorem core_flags {s env out}
    (core : FSCore s.now) (run : eval giftLib s env identityFold = .ok out) : NoFlag out := by
  rw [identityFold,eval.eq_8] at run
  obtain ⟨_,ids,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine Agree.accumulates NoFlag (by simp [NoFlag]) rest ?_
  intro u x a found clean body
  rcases Event.Bound.cond_result body with fresh|same
  · exact fs_flag core ids ⟨_,_,_,rfl,found⟩ fresh
  · rw [v,eval.eq_2] at same
    cases same
    exact clean

theorem either_bit {lib s env a b}
    (e : eval lib s env (either a b) = .ok (.b true)) :
    eval lib s env a = .ok (.b true) ∨ eval lib s env b = .ok (.b true) := by
  rcases or_cond e with ⟨l,_⟩|⟨_,r⟩
  · exact .inl l
  · exact .inr r

theorem no_convert {lib s env} (core : FSCore s.now) :
    eval lib s env (owns "AHR.R6") ≠ .ok (.b true) := by
  intro run
  rw [owns,E.has,eval.eq_5,rule,E.key,eval.eq_1] at run
  obtain ⟨x,r,after⟩ := ok_bind run
  cases x <;> try contradiction
  rename_i vals
  have hit : V.key "规则" "AHR.R6" ∈ vals := by
    simpa [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,List.contains_iff_mem] using after
  rw [f,eval.eq_3,readAt] at r
  obtain ⟨name,member,eq⟩ := core.1 _ (List.mem_append_right (s.now.lookup "y").toList
    (by rw [Invariant.items,need_hit r];exact hit))
  cases eq
  exact (by decide : "AHR.R6" ∉ fsKeys) member

theorem immunity_five {s env a yes force}
    (core : FSCore s.now)
    (run : eval offersLib s env (.call "G7.无视" a) = .ok (.pair yes (.pair force (.b true)))) :
    False := by
  have site : locate immunitySite.key offersLib = some (immunitySite,giftLib) := rfl
  obtain ⟨_,_,r⟩ := Event.Bound.call_result site run
  change eval giftLib _ _ (immunity _) = _ at r
  rw [immunity,eval.eq_7] at r
  obtain ⟨_,_,next⟩ := ok_bind r
  rw [eval.eq_7] at next
  obtain ⟨traits,scan,body⟩ := ok_bind next
  obtain ⟨_,_,_,second,eq⟩ := Agree.pair_run body
  cases eq
  obtain ⟨_,_,_,puppet,eq⟩ := Agree.pair_run second
  cases eq
  rcases either_bit (checked_both puppet).2 with converted|byTrait
  · exact no_convert core converted
  · have clean := core_flags core scan
    cases traits <;> try exact False.elim clean
    rw [trait,E.has,eval.eq_5,v,eval.eq_2,E.key,eval.eq_1] at byTrait
    apply clean
    simpa [need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,List.contains_iff_mem,puppetTrait]
      using byTrait

def SupportedGift (key : V) :=
  key = V.pair (.key "卡" "医生") (.n 1) ∨ key = V.pair (.key "卡" "上位存在") (.n 1)

theorem flags_false {s env a x q} (core : FSCore s.now)
    (run : eval offersLib s env (.call "G7.无视" a) = .ok x)
    (flag : eval offersLib s (("授权标志",x)::q) (v "授权标志").second.second = .ok (.b true)) :
    False := by
  simp only [E.second,eval.eq_4,v,eval.eq_2] at flag
  cases x <;> try contradiction
  rename_i tail
  cases tail <;> try contradiction
  cases flag
  exact immunity_five core run

theorem has_key {lib s env a u name}
    (key : eval lib s env a = .ok u)
    (yes : eval lib s env (hasKey a name) = .ok (.b true)) :
    u = .pair (.key "卡" name) (.n 1) := by
  obtain ⟨_,left,right⟩ := equal_values yes
  rw [key] at left
  cases left
  rw [byKey,E.pair,eval.eq_5,card,E.key,eval.eq_1,E.n,eval.eq_1] at right
  cases right
  rfl

theorem five_key {s label u} (core : FSCore s.now)
    (origin : Rule.Friendly.Evidence.Gift.Origin offersLib s fiveArg label u) :
    SupportedGift (keyAt origin.a origin.i) := by
  have approval := (checked_both origin.permitted).2
  have blank : eval offersLib s origin.facts (present userVar.second) = .ok (.b false) := by
    rw [present,eval.eq_4,E.second,eval.eq_4,origin.request]
    rfl
  have isMaster : eval offersLib s origin.facts (isJ userVar.first) = .ok (.b true) := by
    rw [isJ,E.eq,eval.eq_5,E.first,eval.eq_4,origin.request,seat,E.key,eval.eq_1]
    simp [fiveArg,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  rw [Death.eval_cond blank,if_neg (by decide : false ≠ true),Friendly.authorized,
    Death.eval_cond isMaster,if_pos rfl,eval.eq_7] at approval
  obtain ⟨x,run,decision⟩ := ok_bind approval
  rcases either_bit decision with puppet|regular
  · exact False.elim (flags_false core run (checked_both puppet).1)
  have actual : eval offersLib s (("授权标志",x)::origin.facts) keyVar = .ok (keyAt origin.a origin.i) := by
    simpa only [keyVar,actorVar,idxVar,inc,E.pair,E.first,v,eval.eq_5,eval.eq_4,eval.eq_2,
      E.n,eval.eq_1,List.lookup_cons,beq_iff_eq,String.reduceEq,↓reduceIte] using origin.current
  rcases either_bit (checked_both regular).2 with doc|sup
  · exact Or.inl (has_key actual (checked_both doc).1)
  · exact Or.inr (has_key actual (checked_both sup).1)

def ActiveGift (r : Row) := ∃ key data, r.lookup "activeUse" = some (.just (.pair key data)) ∧ SupportedGift key

theorem five_active {s rows u x r} (core : FSCore s.now)
    (run : eval offersLib s [("使用者及内调",fiveArg)] offered = .ok rows)
    (seen : Has (.pair x u) rows) (installed : r.lookup "activeUse" = some (.just u)) :
    ActiveGift r := by
  obtain ⟨origin⟩ := from_offer run seen
  rw [origin.value] at installed
  exact ⟨_,_,installed,five_key core origin⟩

theorem FSCore.at_window {s : State} (core : FSCore s.now) :
    FSCore (view 0 s).now := by
  unfold FSCore FSSelection
  rw [Invariant.items,window (t:=ruleT) (by decide +kernel),window (t:=seqT ruleT) (by decide +kernel),
    window (t:=.key "模组") (by decide +kernel)]
  exact core

open Rule.Friendly.Evidence in
theorem gift_at_five {s m l}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (core : FSCore s.now)
    (src : s.pc = pcAt "五任意") (edge : step program s l = .ok m)
    (mid : m.pc = pcAt "拒绝判定") : ActiveGift m.now := by
  have row : Rule.Progress.rows "五任意" = [Round.optional.head (by decide)] := rfl
  have card : (Round.optional.head (by decide)).offer =
      .select History.author (endOption.cat (actMenu.cat fiveMenu)) := rfl
  obtain ⟨n,x,u,node,env,tail,exec,bind,menu,has⟩ :=
    Rule.Progress.selected_at verified full src edge row card
  obtain ⟨_,g,out,hit,mem,cond,land⟩ := Agree.taken_exit exec
  rw [bind] at hit
  cases hit
  rw [tail,mid] at land
  have yes : g = Round.isFriend := by
    rw [node] at mem
    rw [show (Round.optional.head (by decide)).effect.exits =
      [(Round.isAct,Flow.jump "任意提交"),(Round.isFriend,fiveJump),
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
      (atPoint s (Round.optional.head (by decide)).point).now.lookup k := by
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
  have exactFrame : agree snap (atPoint s (Round.optional.head (by decide)).point) :=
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
  have visible : FSCore (atPoint s (Round.optional.head (by decide)).point).now := by
    change FSCore (view (Round.optional.head (by decide)).point s).now
    rw [any_view (show Round.optional.head (by decide) ∈ program.nodes from by
      have present : Round.optional.head (by decide) ∈ Rule.Progress.rows "五任意" := by rw [row];simp
      exact (List.mem_filter.mp present).1)]
    exact core.at_window
  exact five_active visible rows issued look

end Joint.Plot
