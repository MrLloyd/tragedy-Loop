import Rules.ProgressRevisitLeg

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


def treeGuard := both (no Friendly.isEnd) isTree

theorem tree_guard {g out}
    (has : (g,out) ∈ (slot 0).effect.exits) (dest : reaches "御神木提交" (g,out)) :
    g = treeGuard := by
  have found := List.mem_filter.mpr ⟨has,dest⟩
  rw [show (slot 0).effect.exits.filter (reaches "御神木提交") =
      [(treeGuard,Flow.jump "御神木提交")] by rfl,List.mem_singleton] at found
  exact (Prod.mk.inj found).1

theorem tree_selected {s t l} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (pc : s.pc = pcAt "六友好")
    (e : reviewStep program s policy l = .ok t) (endAt : t.pc = pcAt "御神木提交") :
    eval sixLib (atPoint s 200) unitEnv (no ((f "friendTree").has treeKey)) = .ok (.b true) := by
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
  rw [tree_guard (node ▸ exits) dest] at taken
  have offer := (bound_at verified full norm).2.2
  rw [show n.node.offer = .select ownerGroup (expr "G7.第六阶段") by rw [node];rfl] at offer
  have argsEq : args = [("输入",label)] := by
    rw [select_one offer] at bound
    exact Except.ok.inj bound.symm
  subst args
  have chosen := (and_yes taken).2
  simp only [Sample.rowsKept,List.mem_cons,List.mem_append,List.mem_map] at member
  rcases member with rfl|tree|⟨x,yes,rfl⟩
  · simp [isTree,Flow.x,E.first,E.eq,txt,E.key,stopV,v,eval.eq_2,eval.eq_4,eval.eq_5,
      eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at chosen
  · exact (from_tree (real_sample verified full).tree ⟨_,_,_,rfl,tree⟩).2
  · obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := row_tags verified full x (List.mem_filter.mp yes).1
    rw [eq] at chosen
    simp [isTree,Flow.x,E.first,E.eq,txt,E.key,rendered,v,eval.eq_2,eval.eq_4,eval.eq_5,
      eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at chosen

theorem tree_debit {s m l n env g out}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "六友好") (e : Transit s m l n env g out)
    (edge : reviewStep program s policy l = .ok m) (mid : m.pc = pcAt "御神木提交")
    (fixed : Rule.Progress.SameReading s m) :
    treeSlots m.now < treeSlots s.now := by
  have node : n.node = slot 0 := by_key e.mem (same_pc (e.pc.symm.trans pc)) rfl
  have hit : reaches "御神木提交" (g,out) := by simp only [reaches,e.jump mid];rfl
  have selected := e.guard
  rw [tree_guard (node ▸ e.entry) hit,show n.node.point = 200 by rw [node];rfl] at selected
  have tree : eval program.library (atPoint s 200) (env ++ n.env) isTree = .ok (.b true) :=
    (and_yes selected).2
  have loop : grant program.schema 200 .now "loop" = some .nat := by decide +kernel
  have day : grant program.schema 200 .now "day" = some .nat := by decide +kernel
  have old : grant program.schema 200 .now "friendTree" = some (seqT (.pair .nat .nat)) := by decide +kernel
  obtain ⟨l,rl,_⟩ := Rule.Progress.state_read full loop
  obtain ⟨d,rd,_⟩ := Rule.Progress.state_read full day
  obtain ⟨xs,rt,valid⟩ := Rule.Progress.state_read full old
  obtain ⟨vs,rfl,_⟩ := typed_many valid
  have date : ∀ lib scope, eval lib (atPoint s 200) scope treeKey = .ok (dayAt s.now) := by
    intro lib scope
    rw [treeKey,E.pair,eval.eq_5,field_now ((visible_lookup loop _).trans rl),
      field_now ((visible_lookup day _).trans rd),dayAt,fieldAt,fieldAt,rl,rd]
    rfl
  have missing := unnot (tree_selected verified full pc edge mid)
  rw [E.has,eval.eq_5,field_now ((visible_lookup old _).trans rt),date] at missing
  have absent : dayAt s.now ∉ vs := by
    simpa [Bind.bind,Except.bind,Binary.apply,Bool.eq_false_iff,List.contains_iff_mem] using missing
  obtain ⟨v,ev,look⟩ := tree_write e pc
  rw [decideTree,Death.eval_cond tree,if_pos rfl,nextTree,E.cat,eval.eq_5,
    field_now ((visible_lookup old _).trans rt),Flow.grantOne,E.one,eval.eq_4,date] at ev
  cases ev
  simp [treeSlots,(stage_same fixed).2,Invariant.items,look,rt,absent,V.pack,arrange]

end Rule.Friendly.Evidence.Gift
