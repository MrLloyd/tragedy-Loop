import Rules.FriendlyReviewChoice

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 8400
set_option maxHeartbeats 950000

theorem select_one {lib s env who original m b dom}
    (bind : bindOffer lib s env (.select who original) = .ok (m,dom,b)) : b = .one := by
  unfold bindOffer at bind
  obtain ⟨_,_,r⟩ := Cost.ok_bind bind
  obtain ⟨_,_,r⟩ := Cost.ok_bind r
  obtain ⟨_,_,r⟩ := Cost.ok_bind r
  split at r <;> try contradiction
  cases r
  rfl

theorem from_tree {lib s env u x}
    (run : eval lib s env treeMenu = .ok u) (mem : Has x u) :
    (∃ data, x = .pair (.key "文本" "能力") data) ∧
    eval lib s env (no ((f "friendTree").has treeKey)) = .ok (.b true) := by
  unfold treeMenu at run
  obtain ⟨h,run⟩ := yes_branch run mem
  obtain ⟨_,_,_,_,_,_,run,mem⟩ := unpack run mem
  unfold collect at run
  obtain ⟨_,_,_,_,_,_,run,mem⟩ := unpack run mem
  obtain ⟨a,b,eq,e,_⟩ := joined (one_value run mem)
  rw [txt,E.key,eval.eq_1] at e
  cases e
  refine ⟨⟨b,eq⟩,?_⟩
  exact (and_yes (and_yes h).2).1

def lastGuard := both (no Friendly.isEnd) (both (no isTree) (.b true))
theorem last_guard {g out}
    (has : (g,out) ∈ (slot 0).effect.exits) (dest : reaches "拒绝判定" (g,out)) :
    g = lastGuard := by
  have found := List.mem_filter.mpr ⟨has,dest⟩
  rw [show (slot 0).effect.exits.filter (reaches "拒绝判定") =
      [(lastGuard,Flow.jump "拒绝判定")] by rfl,List.mem_singleton] at found
  exact (Prod.mk.inj found).1

theorem only_normal {s env lib a label}
    (real : Real s a)
    (member : label ∈ a.rowsKept)
    (ran : eval lib s (("输入",label)::env) lastGuard = .ok (.b true)) :
    ∃ x ∈ a.rows, a.allowed x ∧ label = x.1 := by
  simp only [Sample.rowsKept,List.mem_cons,List.mem_append,List.mem_map] at member
  rcases member with rfl|tree|⟨x,yes,rfl⟩
  · simp [lastGuard,Friendly.isEnd,Flow.x,E.first,E.eq,txt,E.key,stopV,no,both,
      v,eval.eq_6,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_1,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,isTree,E.b] at ran
  · obtain ⟨⟨u,rfl⟩,_⟩ := from_tree real.tree ⟨_,_,_,rfl,tree⟩
    simp [lastGuard,Friendly.isEnd,Flow.x,E.first,E.eq,txt,E.key,no,both,
      v,eval.eq_6,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_1,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,isTree,E.b] at ran
  · exact ⟨x,(List.mem_filter.mp yes).1,(List.mem_filter.mp yes).2,rfl⟩

theorem declare_true {s env lib label u}
    (tag : RowData label u) :
    eval lib s (("输入",label)::env) isDeclaration = .ok (.b true) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := tag
  simp [isDeclaration,Flow.x,E.first,E.eq,txt,E.key,rendered,v,eval.eq_2,eval.eq_4,
    eval.eq_5,eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]

theorem declaration {s t l} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (pc : s.pc = pcAt "六友好")
    (e : reviewStep program s policy l = .ok t) (endAt : t.pc = pcAt "拒绝判定") :
    ∃ x ∈ (sample s).rows, (sample s).allowed x ∧ t.now.lookup "activeUse" = some (.just x.2) := by
  obtain ⟨raw,z,effectiveStep,mem⟩ := reviewStep_iff.mp e
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp raw
  obtain ⟨_,here,member,key,_⟩ := normalized_offer norm
  rw [pc] at here
  simp only [pcAt,Control.Cursor.live.injEq,Control.Work.run.injEq] at here
  have node : n.node = slot 0 :=
    by_key member (show n.node.key = "六友好" by rw [key,← here.1]) rfl
  have pt : n.node.point = 200 := by rw [node]; rfl
  rw [(actual_filter verified full norm pt).2] at effectiveStep
  cases effectiveStep
  rw [menu_labels] at mem
  obtain ⟨label,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨g,out,args,exits,dest,bound,taken⟩ := crossed run endAt
  rw [last_guard (node ▸ exits) dest] at taken
  have offer := (bound_at verified full norm).2.2
  rw [show n.node.offer = .select ownerGroup (expr "G7.第六阶段") by rw [node];rfl] at offer
  have argsEq : args = [("输入",label)] := by
    rw [select_one offer] at bound
    exact Except.ok.inj bound.symm
  subst args
  rw [pt] at taken
  obtain ⟨x,m,allowed,rfl⟩ := only_normal (real_sample verified full) member taken
  have pos : ("activeUse",E.cond isDeclaration (.un .just sixUse) absentUse) ∈ n.node.effect.patch := by
    rw [node]
    exact List.mem_iff_getElem?.mpr ⟨3,rfl⟩
  obtain ⟨val,ev,write⟩ := simple_lookup run bound (by rw [node];rfl) pos
  rw [pt,List.singleton_append,Death.eval_cond (declare_true (row_tags verified full x m)),if_pos rfl,
    eval.eq_4] at ev
  obtain ⟨u,h,unary⟩ := ok_bind ev
  rw [declared verified full (by simp) m h] at unary
  cases unary
  exact ⟨x,m,allowed,write⟩

end Rule.Friendly.Evidence.Gift
