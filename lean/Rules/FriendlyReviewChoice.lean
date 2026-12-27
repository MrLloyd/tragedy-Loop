import Rules.FriendlyReviewSelected

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000

noncomputable def firstUser (s : State) := (sample s).owner
def leaderLib := program.library.drop 246
def rotationDef : Formula := ⟨"G5.轮值","偏移",.nat,Deal.seatT,rotate⟩
theorem leader_site : locate "G5.轮值" program.library = some (rotationDef,leaderLib) := by rfl
theorem outer_site : locate "G5.轮值" sixLib = some (rotationDef,leaderLib) := by rfl

theorem rotate_agrees {s t : Snapshot}
    (eq : s.now.lookup "leader" = t.now.lookup "leader") (env : Row) :
    eval leaderLib s env rotate = eval leaderLib t env rotate := by
  simp only [rotate,Casting.get,f,seat,v,klist,E.eq,E.n,E.key,eval.eq_1,eval.eq_2,eval.eq_3,
    eval.eq_5,eval.eq_6,readAt,eq]

theorem leader_read {s : State} (real : Real (atPoint s 200) (sample s)) :
    eval leaderLib (atPoint s 200) [("偏移",.n 0)] rotate = .ok (firstUser s) ∧
    (sample s).inner = .null keyT := by
  obtain ⟨owner,rest,eq,lead,opt⟩ := joined real.owner
  obtain ⟨v,index,rotate⟩ := extracted outer_site lead
  rw [E.n,eval.eq_1] at index
  cases index
  rw [absentKey,eval.eq_1] at opt
  cases opt
  have parts := V.pair.inj eq
  exact ⟨rotate.trans (congrArg Except.ok parts.1.symm),parts.2⟩

theorem which_user {s} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) :
    ∃ name, firstUser s = .key "席" name ∧ name ≠ "J" := by
  obtain ⟨a,b,c,nd,_,_,owner,_⟩ := actual_order verified full
  obtain ⟨v,index,localized⟩ := extracted leader_site (owner [])
  rw [E.n,eval.eq_1] at index
  cases index
  have given := (leader_read (real_sample verified full)).1
  have eq : (atPoint s 200).now.lookup "leader" = (atPoint s 20).now.lookup "leader" :=
    (visible_lookup (show grant program.schema 200 .now "leader" = some (.opt Deal.seatT)
      by decide +kernel) s.now).trans
    (visible_lookup (show grant program.schema 20 .now "leader" = some (.opt Deal.seatT)
      by decide +kernel) s.now).symm
  have ne : a ≠ "J" := by
    intro same
    exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl same.symm))
  exact ⟨a,Except.ok.inj ((given.symm.trans (rotate_agrees eq _)).trans localized),ne⟩

theorem leader_actual {s t : State} {pt}
    (real : Real (atPoint s 200) (sample s))
    (same : t.now.lookup "leader" = s.now.lookup "leader")
    (vis : grant program.schema pt .now "leader" = some (.opt Deal.seatT)) (env : Row) :
    eval program.library (atPoint t pt) env leader = .ok (firstUser s) := by
  have eq : (atPoint t pt).now.lookup "leader" = (atPoint s 200).now.lookup "leader" :=
    (visible_lookup vis t.now).trans (same.trans
      (visible_lookup (show grant program.schema 200 .now "leader" = some (.opt Deal.seatT)
        by decide +kernel) s.now).symm)
  have val := (rotate_agrees eq _).trans (leader_read real).1
  exact apply_call leader_site (value := .n 0) (by rw [E.n,eval.eq_1];rfl) val

theorem rows_actual {s} (real : Real (atPoint s 200) (sample s)) (env : Row) :
    eval program.library (atPoint s 200) env (offeredRows (regular leader)) =
      .ok (.many .seq choiceT ((sample s).rows.map encoded)) := by
  have source := real.choices
  have located : locate "G7.可声明" menuLib =
      some (⟨"G7.可声明","使用者及内调",queryT,seqT choiceT,offered⟩,offersLib) := by rfl
  obtain ⟨p,arg,body⟩ := extracted located source
  simp [v,eval.eq_2,need] at arg
  rw [← arg] at body
  apply apply_call offer_site _ body
  rw [regular,E.pair,eval.eq_5,leader_actual (s := s) (t := s) real rfl
      (show grant program.schema 200 .now "leader" = some (.opt Deal.seatT) by decide +kernel),
    absentKey,eval.eq_1,(leader_read real).2]
  rfl

theorem row_tags {s} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) :
    ∀ x ∈ (sample s).rows, RowData x.1 x.2 := by
  have node : slot 0 ∈ program.nodes := by
    have listed : slot 0 ∈ named "六友好" := by
      rw [show named "六友好" = [slot 0] by rfl]
      exact List.mem_singleton.mpr rfl
    exact (List.mem_filter.mp listed).1
  obtain ⟨_,check⟩ := verify_checked verified node
  have typed : infer program.schema 200 program.library [] "" (offeredRows (regular leader)) =
      .ok (seqT choiceT) := by rfl
  obtain ⟨out,e,valid⟩ := eval_total (complete_reads full 200) check.library (vacuous []) typed
  change eval program.library (atPoint s 200) [] (offeredRows (regular leader)) = _ at e
  rw [rows_actual (real_sample verified full)] at e
  cases e
  obtain ⟨_,_,ran⟩ := extracted offer_site (rows_actual (real_sample verified full) [])
  intro x present
  exact tags ran ⟨_,_,_,rfl,List.mem_map.mpr ⟨x,present,rfl⟩⟩ valid

def moveLookup (lib : Library) (s : Snapshot) (env : Row) (old x : V) :=
  eval lib s (("取声明",x)::("命中.取声明",old)::env)
    (.cond ((v "取声明").first.eq Flow.x) (v "取声明").second (v "命中.取声明"))

theorem find_actual {lib s} {env : Row} {label} {xs : List Pair} {init output use}
    (input : env.lookup "输入" = some label)
    (rows : ∀ x ∈ xs, RowData x.1 x.2)
    (showKey : RowData label use)
    (hit : (label,use) ∈ xs ∨ init = use)
    (ran : List.foldlM (moveLookup lib s env) init (xs.map encoded) = .ok output) :
    output = use := by
  induction xs generalizing init with
  | nil => cases ran; exact hit.resolve_left List.not_mem_nil
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [List.map_cons,List.foldlM_cons] at ran
    obtain ⟨v,one,rest⟩ := ok_bind ran
    apply ih (init := v) (fun x m => rows _ (List.mem_cons_of_mem _ m)) _ rest
    have eq : moveLookup lib s env init (encoded (a,b)) = .ok (if a == label then b else init) := by
      simp only [moveLookup,encoded,Casting.v,Flow.x,E.first,E.second,E.eq,eval.eq_2,eval.eq_4,
        eval.eq_5,eval.eq_6,List.lookup_cons,input,need,beq_self_eq_true]
      by_cases e : a = label <;>
        simp [e,Bind.bind,Except.bind,Unary.apply,Binary.apply]
    rw [eq] at one
    cases one
    by_cases e : a = label
    · right
      simp only [e,beq_self_eq_true,if_true]
      subst a
      exact unique_use (rows _ (List.mem_cons_self ..)) showKey
    · simp [e,Ne.symm e] at hit ⊢
      exact hit

theorem declared {s} {env : Row} {x : Pair} {output}
    (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s))
    (input : env.lookup "输入" = some x.1)
    (mem : x ∈ (sample s).rows)
    (run : eval program.library (atPoint s 200) env sixUse = .ok output) :
    output = x.2 := by
  rw [sixUse,declaredUse,Deal.lookup,eval.eq_8,rows_actual (real_sample verified full)] at run
  obtain ⟨_,_,rest⟩ := ok_bind (show (eval program.library (atPoint s 200) env emptyUse >>= fun z =>
    ((sample s).rows.map encoded).foldlM (moveLookup program.library (atPoint s 200) env) z) =
       .ok output from run)
  exact find_actual input (row_tags verified full) (row_tags verified full _ mem) (.inl mem) rest

end Rule.Friendly.Evidence.Gift
