import Rules.Reachability
import Rules.RosterRoles
import Rules.RosterPlacement
import Rules.PowerRequests
import Rules.FlowRequests

/-! 独立验收 G4 至 G6、G9、G11 和 G12。只允许实际制作、可达及地址前提。 -/
namespace Rule.FlowReview
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
open Finale.Answers
set_option maxRecDepth 22000
set_option maxHeartbeats 2250000

theorem place {c s k} (reach : GameReach c s)
    (pc : s.pc = pcAt k) (key : k ∈ ["后手放置","放置0","放置1","放置2"]) :
    ∃ ls, Machine.enabled program s = .ok ls ∧ ls ≠ [] ∧
      ∀ l, l ∈ ls ↔ ∃ next, step program s l = .ok next := by
  obtain ⟨_,init,h⟩ := reach
  exact Installed.placement_progress init h pc key

example {c s} (reach : GameReach c s) (running : outcome s = none) :
    (∃ l t, step program s l = .ok t) ∧ (∃ l t, reviewStep program s policy l = .ok t) :=
  ⟨reachable_progress _ _ reach running,reachable_effective _ _ reach running⟩

example {c s} (reach : GameReach c s) :
    Tape Finale.roundGraph (pcAt "首队长") s.log s.pc ∧ Plain s.pc := by
  obtain ⟨_,init,h⟩ := reach
  exact Finale.round_prefix init h

theorem entrances {c s k} (reach : GameReach c s) (pc : s.pc = pcAt k) :
    (k = "整组推理" → Finale.Prior Finale.roundGraph k s.log [("分流",.auto)]) ∧
    (k = "决战准备" → Finale.Prior Finale.roundGraph k s.log
      [("商议",.pick),("整组推理",.words),("分流",.auto)]) ∧
    (k = "答题" → Finale.Prior Finale.roundGraph k s.log [("决战准备",.auto),("判定",.auto)]) ∧
    (k = "判定" → Finale.Prior Finale.roundGraph k s.log [("答题",.pick)]) := by
  obtain ⟨_,init,h⟩ := reach
  exact (Finale.round_previous init h pc).2.2.2.2.2.2.2

def heroes := ["0","1","2"].map (V.key "席")
def participants (denied : List V) := heroes.filter fun x => !denied.contains x

theorem eligible_exact {s env out}
    (run : eval program.library s env Round.eligibility = .ok out) :
    ∃ k t denied, eval qualifiedLib s [] (expr "LL.背叛") = .ok (.many k t denied) ∧
      out = .many .seq Deal.seatT (participants denied) := by
  rw [Round.eligibility,unit_call qualify_links.1] at run
  change eval qualifiedLib s _ Finale.eligibility = .ok out at run
  obtain ⟨_,_,_,src,_,forward,_⟩ := flat_trace run
  rw [Finale.heroes,klist,eval.eq_1] at src
  cases src
  obtain ⟨_,⟨_,_,_,one⟩,_⟩ := forward _ (List.mem_cons_self ..)
  obtain ⟨_,guard⟩ := cond_bit one
  rw [no,eval.eq_4] at guard
  obtain ⟨_,hit,_⟩ := ok_bind guard
  rw [E.has,eval.eq_5] at hit
  obtain ⟨data,e,rest⟩ := ok_bind hit
  obtain ⟨_,_,op⟩ := ok_bind rest
  cases data <;> try contradiction
  rw [unit_eq] at e
  rename_i k t denied
  refine ⟨k,t,denied,e,?_⟩
  apply Except.ok.inj
  rw [← run]
  unfold Finale.eligibility participants
  refine keep_eval (src:=Finale.heroes) (t':=Deal.seatT) (by rw [Finale.heroes,klist,eval.eq_1];rfl) ?_
  intro x prev
  rw [no,eval.eq_4,E.has,eval.eq_5,unit_eq,e,v,eval.eq_2]
  rfl

/-- 资格始终由本局一个真实的清盘前状态给出。整组推理、答题与判定不重新筛席。 -/
def From (first s : State) (xs : List V) :=
  ∃ pre, Reach program first pre ∧ (∃ l t, step program pre l = .ok t ∧ Reach program t s) ∧
    ((pre.pc = pcAt "商议" ∧ xs = heroes) ∨
      (pre.pc = pcAt "分流" ∧ ∃ k t denied,
        eval qualifiedLib (view 83 pre) [] (expr "LL.背叛") = .ok (.many k t denied) ∧
        xs = participants denied))

def Held (first s : State) := ∀ k, s.pc = pcAt k → k ∈ finalKeys →
  ∃ xs, s.now.lookup "eligible" = some (.many .seq Deal.seatT xs) ∧ From first s xs

theorem lock_sites : program.nodes.all (fun n => n.effect.exits.all (fun e =>
    (!(election n e.1 "决战准备") || n.key == "商议") &&
    (n.point != 83 || n.key == "分流"))) = true := by decide +kernel

theorem recorded {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : Held first s := by
  induction reach with
  | initial =>
    intro k pc m
    rw [(Finale.initial_control init).2] at pc
    rw [← same_pc pc] at m
    exact False.elim ((by decide : "首队长" ∉ finalKeys) m)
  | @extend s t l prev edge ih =>
    intro k pc m
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have rule : finalTarget n.node g (target out) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp final_graph n.node e.mem) (g,out) e.entry
    have source := List.all_eq_true.mp (List.all_eq_true.mp lock_sites n.node e.mem) (g,out) e.entry
    rw [e.jump pc] at rule
    simp only [finalTarget,List.contains_iff_mem.mpr m,Bool.not_true,Bool.false_or,Bool.or_eq_true] at rule
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true,bne_iff_ne] at source
    have guard := e.guard
    rcases rule with (vote|endGate)|unchanged
    · have exactVote := vote
      simp only [election,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at vote
      obtain ⟨⟨⟨rfl,x⟩,single⟩,written⟩ := vote
      have key := source.1.resolve_left (by simp [exactVote])
      obtain ⟨_,run,h⟩ := simple_lookup e.run e.bound single (Agree.containsWrite_mem written)
      rw [sameE_eq x] at guard
      unfold view at guard
      rw [voteRecord,Death.eval_cond guard,if_pos rfl,History.people,klist,eval.eq_1] at run
      cases run
      exact ⟨heroes,h,s,prev,⟨l,t,edge,.initial⟩,.inl ⟨e.pc.trans (congrArg pcAt key),rfl⟩⟩
    · simp only [admission,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff,
        Bool.not_eq_true] at endGate
      obtain ⟨⟨⟨⟨pt,single⟩,written⟩,_⟩,direction⟩ := endGate
      have key := source.2.resolve_left (by simp [pt])
      obtain ⟨_,run,h⟩ := simple_lookup e.run e.bound single (Agree.containsWrite_mem written)
      rw [pt] at guard run
      have entered : eval program.library (view 83 s) (env ++ n.env) isDuel = .ok (.b true) := by
        rcases direction with ⟨_,a⟩|⟨_,b⟩
        · rw [sameE_eq a] at guard
          exact checked_each guard _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
        · rw [sameE_eq b] at guard
          exact (checked_both (checked_both guard).2).1
      change eval program.library (view 83 s) _ endRecord = _ at run
      rw [endRecord,Death.eval_cond entered,if_pos rfl] at run
      obtain ⟨_,_,xs,denied,rfl⟩ := eligible_exact run
      exact ⟨_,h,s,prev,⟨l,t,edge,.initial⟩,.inr ⟨e.pc.trans (congrArg pcAt key),_,_,xs,denied,rfl⟩⟩
    · simp only [Rule.Progress.carried,Bool.and_eq_true,List.contains_iff_mem] at unchanged
      obtain ⟨xs,h,p,prior,⟨label,after,lock,more⟩,past⟩ := ih _ e.pc unchanged.1.2
      exact ⟨_,(kept_field e.run unchanged.2).trans h,p,prior,
        ⟨label,after,lock,.extend more edge⟩,past⟩

theorem qualifications {c s k} (reach : GameReach c s) (pc : s.pc = pcAt k)
    (m : k ∈ ["整组推理","决战准备","答题","判定"]) :
    (∃ first xs, Flow.beginGame program extra c = .ok first ∧
      s.now.lookup "eligible" = some (.many .seq Deal.seatT xs) ∧ From first s xs ∧
      xs ≠ [] ∧ xs.Nodup ∧ xs ⊆ heroes) ∧ (k = "整组推理" → Deducer s) := by
  obtain ⟨first,init,h⟩ := reach
  obtain ⟨xs,lookup,pre⟩ := recorded init h _ pc m
  have seq : xs.Sublist heroes := by
    rcases pre with ⟨_,_,_,⟨_,rfl⟩|⟨_,_,_,_,_,rfl⟩⟩
    · exact .refl _
    · exact List.filter_sublist
  exact ⟨⟨first,xs,init,lookup,pre,fun nil => eligible_reach init h pc m _
    (nil ▸ lookup),seq.nodup (by simp [heroes]),seq.subset⟩,(locked_reach init h _ pc m).2⟩

theorem stable {c s l t k} (reach : GameReach c s) (pc : s.pc = pcAt k)
    (m : k ∈ finalKeys) (edge : step program s l = .ok t) :
    t.now.lookup "eligible" = s.now.lookup "eligible" := by
  obtain ⟨_,init,h⟩ := reach
  obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init h edge
  have check : program.nodes.all (fun n => !finalKeys.contains n.key ||
      Event.Evidence.frame n "eligible") = true := by decide +kernel
  have hit := List.all_eq_true.mp check n.node e.mem
  have mem := List.contains_iff_mem.mpr (show n.node.key ∈ finalKeys from (same_pc (pc.symm.trans e.pc)) ▸ m)
  simp only [mem,Bool.not_true,Bool.false_or] at hit
  exact Event.Evidence.same_field e.run hit

theorem remaining_nonempty {c s} (reach : GameReach c s) (pc : s.pc = pcAt "答题") :
    available s ∧ 0 < countLeft s := by
  obtain ⟨_,init,h⟩ := reach
  have held := eligible_reach init h pc (by decide)
  have openSet : available s := by
    cases h with
    | initial =>
      rw [(Finale.initial_control init).2] at pc
      exact False.elim ((by decide : "首队长" ≠ "答题") (same_pc pc))
    | extend prev edge => exact (previous (Invariant.reachable_layout init prev).1 edge pc held).1
  refine ⟨openSet,?_⟩
  obtain ⟨_,_,e,ne⟩ := openSet
  simp only [countLeft,e]
  exact List.length_pos_iff.mpr ne

example {c s l t} (reach : GameReach c s) (edge : step program s l = .ok t)
    (pc : t.pc = pcAt "判定") : Current t ∧ countLeft t = countLeft s := by
  obtain ⟨_,init,h⟩ := reach
  exact selected (Invariant.reachable_layout init h).1 edge pc

example {c s l t} (reach : GameReach c s) (pc : s.pc = pcAt "判定")
    (edge : step program s l = .ok t) (more : t.pc = pcAt "答题") :
    countLeft t < countLeft s := shrinking_questions reach pc edge more

def doubled : V → Bool
  | .pair _ (.pair _ (.just _)) => true
  | _ => false

def pieces (item : V) :=
  (if doubled item then ["表","里"] else ["单"]).map fun side =>
    V.pair (Invariant.key item) (.key "文本" side)

def faceBody :=
  let a := v "制作身份"
  let sides := E.cond (present a.second.second)
    (klist "文本" ["表","里"]) (klist "文本" ["单"])
  collect "题面" sides Finale.questionT (.pair a.first (v "题面"))

theorem side_output {lib s env x vs}
    (ok : Produced lib s env "制作身份" faceBody x vs) (acc : V) :
    eval lib s (("制作身份",x)::("累计.制作身份",acc)::env) faceBody =
      .ok (.many .seq Finale.questionT (pieces x)) := by
  obtain ⟨prior,kind,typ,run⟩ := ok
  obtain ⟨aType,vals,out,source,eq,src,dst⟩ := flat_trace run
  obtain ⟨flag,test⟩ := cond_bit source
  clear run source eq src dst
  simp only [present,E.second,v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,
    need,Bind.bind,Except.bind] at test
  cases x <;> try contradiction
  case pair a b =>
    cases b <;> try contradiction
    case pair front back =>
      cases back <;> try contradiction
      all_goals
        simp only [faceBody,collect,pieces,doubled,Invariant.key,↓reduceIte,Bool.false_eq_true,
          List.map_cons,List.map_nil]
        first
        | refine flat_rows (encode:=id) (a:=Casting.textT) (f:=fun y => [V.pair a y])
            (xs:=[V.key "文本" "单"]) ?_ ?_
        | refine flat_rows (encode:=id) (a:=Casting.textT) (f:=fun y => [V.pair a y])
            (xs:=[V.key "文本" "表",V.key "文本" "里"]) ?_ ?_
        · simp only [present,klist,E.second,v,eval.eq_6,eval.eq_4,eval.eq_2,eval.eq_1,
            List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,Unary.apply]
          rfl
        · intro y m u
          refine ⟨(V.pair a y).ty,?_⟩
          simp only [id,E.one,E.pair,E.first,v,eval.eq_4,eval.eq_5,eval.eq_2]
          rfl

def questionLib := Rule.Progress.after qLib "G9.题键"
def castingLib := Rule.Progress.after questionLib "F2.f₀"
theorem question_links :
    Linked qLib "G9.题键" "_单位" Finale.questions ∧
    Linked questionLib "F2.f₀" "_单位" roleExpr ∧
    Linked castingLib "F2.复制" "_单位" baseExpr :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem cast_keys {s env out} (run : eval questionLib s env roles = .ok out) :
    ∃ xs, out = .many .seq ordT xs ∧ xs.map Invariant.key = Invariant.names s.now := by
  change eval _ _ _ (expr "F2.f₀") = _ at run
  rw [unit_call question_links.2.1,roleExpr] at run
  obtain ⟨_,_,ys,src,rfl,same⟩ :=
    Ledger.RoleMap.collect_keys run (fun _ _ _ e => Ledger.RoleMap.keep_key e)
  change eval castingLib _ _ (expr "F2.复制") = _ at src
  rw [unit_call question_links.2.2] at src
  obtain ⟨_,eq,keys⟩ := Ledger.RoleMap.copies src
  cases eq
  exact ⟨_,rfl,same.trans keys⟩

theorem assembled {s t qs}
    (run : table s = .ok (.many .seq t qs)) :
    ∃ xs, eval questionLib (scene s 91) [("_单位",.b true)] roles = .ok (.many .seq ordT xs) ∧
      xs.map Invariant.key = Invariant.names s.now ∧ qs = xs.flatMap pieces := by
  rw [table,keyList,unit_call question_links.1] at run
  change eval questionLib _ _ (flat "制作身份" roles Finale.questionT faceBody) = _ at run
  obtain ⟨_,xs,_,src,_,forward,_⟩ := flat_trace run
  obtain ⟨_,eq,keys⟩ := cast_keys src
  cases eq
  rw [Ledger.RoleMap.names_eq (t:=s.now) (look s (by decide : 91 ∈ [90,91,92])
    (by simp [fixed] : "roster" ∈ "answered"::"eligible"::fixed))] at keys
  refine ⟨xs,src,keys,?_⟩
  have same := flat_rows (encode:=id) (a:=ordT) (t:=Finale.questionT) (name:="制作身份")
    (body:=faceBody) (xs:=xs) (f:=pieces) (show eval questionLib (scene s 91) [("_单位",.b true)]
      roles = .ok (.many .seq ordT (xs.map id)) from by rw [List.map_id];exact src)
    (fun x m vs => ⟨_,side_output (forward x m).choose_spec.1 _⟩)
  exact (V.many.inj (Except.ok.inj (run.symm.trans same))).2.2

theorem unique_questions {xs : List V} (one : (xs.map Invariant.key).Nodup) :
    (xs.flatMap pieces).Nodup ∧ (xs.flatMap pieces).length = xs.length + (xs.filter doubled).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp one
    obtain ⟨nodup,count⟩ := ih rest
    constructor
    · rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
      refine ⟨?_,nodup,?_⟩
      · cases h : doubled x <;> simp [pieces,h]
      · intro a left b right eq
        obtain ⟨y,mem,h⟩ := List.mem_flatMap.mp right
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        exact fresh (List.mem_map.mpr ⟨y,mem,(V.pair.inj eq).1.symm⟩)
    · cases h : doubled x <;> simp [pieces,h,List.filter_cons] at count ⊢ <;> omega

theorem question_bound {c s t keys} (reach : GameReach c s)
    (run : table s = .ok (.many .seq t keys)) :
    keys.Nodup ∧ (remaining keys (solved s)).Nodup ∧
      ∃ xs, eval questionLib (scene s 91) [("_单位",.b true)] roles = .ok (.many .seq ordT xs) ∧
        xs.map Invariant.key = Invariant.names s.now ∧
        keys.length = (Invariant.names s.now).length + (xs.filter doubled).length ∧
        countLeft s ≤ keys.length := by
  obtain ⟨_,init,h⟩ := reach
  obtain ⟨xs,cast,eq,rfl⟩ := assembled run
  obtain ⟨unique,count⟩ := unique_questions (xs:=xs) (by rw [eq];exact (Ledger.reachable_roster init h).unique)
  refine ⟨unique,List.filter_sublist.nodup unique,xs,cast,eq,?_,?_⟩
  · rw [count,← eq,List.length_map]
  · simp only [countLeft,run]
    exact List.length_filter_le ..

theorem totals {c s k} (reach : GameReach c s) (pc : s.pc = pcAt k)
    (m : k ∈ ["答题","判定"]) :
    ∃ xs, eval questionLib (scene s 91) [("_单位",.b true)] roles = .ok (.many .seq ordT xs) ∧
      xs.map Invariant.key = Invariant.names s.now ∧ 0 < countLeft s ∧
      countLeft s ≤ (Invariant.names s.now).length + (xs.filter doubled).length := by
  have existsQuestion : available s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (remaining_nonempty reach pc).1
    · obtain ⟨_,init,h⟩ := reach
      obtain ⟨_,_,_,_,keys,mem,_⟩ := answered_at init h pc
      exact ⟨_,_,keys,List.ne_nil_of_mem mem⟩
  obtain ⟨_,_,run,nonempty⟩ := existsQuestion
  obtain ⟨_,_,xs,cast,eq,len,upper⟩ := question_bound reach run
  refine ⟨xs,cast,eq,?_,len ▸ upper⟩
  simp only [countLeft,run]
  exact List.length_pos_iff.mpr nonempty

/-- 无题分支的独立替换律。无须假设某合法剧本能制作出空角色表。 -/
theorem skip_exact {s env t q a w}
    (keys : keyList s = .ok (.many .seq t q))
    (done : s.now.lookup "answered" = some (.many .seq Finale.questionT a))
    (seats : s.now.lookup "eligible" = some w) :
    eval program.library s env Flow.skip =
      .ok (if remaining q a = [] then w else .many .seq Deal.seatT []) := by
  have cleared : eval withoutLib s unitEnv (empty todo) =
      .ok (.b (decide (remaining q a = []))) := by
    rw [empty,E.eq,E.size,eval.eq_5,eval.eq_4,initial_todo,open_eq keys done,E.n,eval.eq_1]
    simp [Bind.bind,Except.bind,Binary.apply,Unary.apply,Pure.pure,Except.pure]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [skip_call,noQs,Death.eval_cond cleared]
  by_cases h : remaining q a = []
  · simp only [h,decide_true,↓reduceIte]
    exact field_now seats
  · simp only [if_neg h,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
    rw [E.empty,eval.eq_1]
    rfl

#print axioms place
#print axioms reachable_modes
#print axioms entrances
#print axioms qualifications
#print axioms stable
#print axioms remaining_nonempty
#print axioms Finale.Answers.selected
#print axioms shrinking_questions
#print axioms question_bound
#print axioms totals
#print axioms skip_exact
#print axioms Ledger.flow_issued
#print axioms Ledger.power_ready
#print axioms Ledger.reachable_roles
#print axioms Position.reset_position
#print axioms Position.duel_position

end Rule.FlowReview
