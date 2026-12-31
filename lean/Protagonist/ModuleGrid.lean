import Protagonist.ModuleDeltaWrite

/-! 两侧公开格分别来自同一正式 post 的冻结与当前读法。
    未折叠日期、位置或筹码之前先得到全部带类型的文字行。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Casting Rule.Deal.Evidence Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

def Display (snap : Snapshot) (w : Rule.View) (xs : Grid) :=
  ∃ lib, eval lib (Rule.Source.view snap) unitEnv (History.panel w) = .ok (table xs)

theorem word_grid {x} (ok : Typed x (seqT Casting.textT)) :
    ∃ a, x = words a := by
  obtain ⟨xs,rfl,t⟩ := typed_many ok
  obtain ⟨a,rfl⟩ := represent (f := V.key "文本") (xs := xs) fun y mem => typed_key (t y mem)
  exact ⟨a,rfl⟩

theorem grid {x} (ok : Typed x (seqT History.rowT)) : ∃ a, x = table a := by
  obtain ⟨xs,rfl,t⟩ := typed_many ok
  obtain ⟨a,rfl⟩ := represent (f := cell) (xs := xs) (fun y mem => by
    obtain ⟨_,_,rfl,key,value⟩ := typed_pair (t y mem)
    obtain ⟨k,rfl⟩ := word_grid key
    obtain ⟨v,rfl⟩ := word_grid value
    exact ⟨(k,v),rfl⟩)
  exact ⟨a,rfl⟩

def firstNode := Round.program.nodes[0]'(by decide +kernel)

theorem first_mem : firstNode ∈ Round.program.nodes := List.getElem_mem ..

theorem typecheck :
    expect Round.program firstNode [] "" (expr "F4.冻结") (seqT History.rowT) = .ok () ∧
    expect Round.program firstNode [] "" (expr "F4.当前") (seqT History.rowT) = .ok () :=
  ⟨rfl,rfl⟩

theorem old_link :
    Linked Round.program.library "F4.冻结" "_单位" (History.panel .frozen) ∧
    Linked deltaLib "F4.冻结" "_单位" (History.panel .frozen) ∧
    Progress.after Round.program.library "F4.冻结" = Progress.after deltaLib "F4.冻结" :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,rfl⟩

theorem new_link :
    Linked Round.program.library "F4.当前" "_单位" (History.panel .now) ∧
    Linked deltaLib "F4.当前" "_单位" (History.panel .now) ∧
    Progress.after Round.program.library "F4.当前" = Progress.after deltaLib "F4.当前" :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,rfl⟩

theorem read_grid {snap : Snapshot} {k : String} {w : Rule.View} {env : Row} {x : V}
    (full : Complete Round.program.schema snap)
    (check : expect Round.program firstNode [] "" (expr k) (seqT History.rowT) = .ok ())
    (link : Linked Round.program.library k "_单位" (History.panel w) ∧
      Linked deltaLib k "_单位" (History.panel w) ∧
      Progress.after Round.program.library k = Progress.after deltaLib k)
    (e : eval deltaLib (Source.view snap) env (expr k) = .ok x) :
    ∃ xs, x = table xs ∧ Display snap w xs := by
  obtain ⟨_,checked⟩ := verify_checked Invariant.installed_verify first_mem
  obtain ⟨_,ran,ty⟩ := checked_eval checked full (vacuous env) check
  rw [Source.actual_view first_mem,Progress.unit_call link.1,link.2.2] at ran
  rw [Progress.unit_call link.2.1] at e
  cases Except.ok.inj (ran.symm.trans e)
  obtain ⟨xs,rfl⟩ := grid ty
  exact ⟨xs,rfl,_,e⟩

theorem difference {snap d ms}
    (full : Complete Round.program.schema snap)
    (read : eval deltaLib (Source.view snap) unitEnv History.delta = .ok d)
    (decoded : messages d = .ok ms) :
    ∃ xs ys ks, Display snap .frozen xs ∧ Display snap .now ys ∧
      (∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) ∧ ms = delivered (stream xs ys ks) := by
  rw [History.delta,eval.eq_7] at read
  obtain ⟨_,old,r⟩ := ok_bind read
  obtain ⟨xs,rfl,x⟩ := read_grid full typecheck.1 old_link old
  rw [eval.eq_7] at r
  obtain ⟨_,new,r⟩ := ok_bind r
  obtain ⟨ys,rfl,y⟩ := read_grid full typecheck.2 new_link new
  rw [eval.eq_7] at r
  obtain ⟨_,c,b⟩ := ok_bind r
  obtain ⟨ks,eq,keys⟩ := all_rows deltaLib (Source.view snap) xs ys
  cases Except.ok.inj (c.symm.trans eq)
  exact ⟨xs,ys,ks,x,y,keys,sent b decoded⟩

variable {j : Lean.Json} {root s u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}

theorem current (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) :
    Complete Round.program.schema post := by
  obtain ⟨_,_,p⟩ := h.before
  obtain ⟨_,_,q⟩ := h.after
  exact install_complete (install_complete (Invariant.reachable_layout init reach).1 p) q

theorem displayed (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (a : String) :
    ∃ xs ys ks pre tail, Display post .frozen xs ∧ Display post .now ys ∧
      (∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) ∧
      QuietMsgs pre ∧ QuietMsgs tail ∧
      col a ms = pre ++ col a (delivered (stream xs ys ks)) ++ tail := by
  obtain ⟨d,ds,pre,tail,read,dec,q,r,eq⟩ := h.placement init reach a
  rw [Source.actual_view h.node] at read
  obtain ⟨xs,ys,ks,x,y,keys,rfl⟩ := difference (current h init reach) read dec
  exact ⟨xs,ys,ks,pre,tail,x,y,keys,q,r,eq⟩

theorem visible_step (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (ran : step Round.program s l = .ok u) (a : String) :
    ∃ post xs ys ks pre tail, post.frozen = s.now ∧ post.now = u.now ∧
      Display post .frozen xs ∧ Display post .now ys ∧
      (∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) ∧
      QuietMsgs pre ∧ QuietMsgs tail ∧
      visible u a = visible s a ++ (pre ++ col a (delivered (stream xs ys ks)) ++ tail) := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp ran
  obtain ⟨_,sent,_⟩ := EffectSupport.delta ran
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨xs,ys,ks,pre,tail,x,y,keys,p,t,eq⟩ := displayed h init reach a
  refine ⟨post,xs,ys,ks,pre,tail,h.frozen.2.2.1,?_,x,y,keys,p,t,?_⟩
  · exact (congrArg State.now (h.recorded ran)).symm
  · rw [h.recorded ran,visible_record,← eq]
    rfl

end Joint.ModuleSupport.Delta
