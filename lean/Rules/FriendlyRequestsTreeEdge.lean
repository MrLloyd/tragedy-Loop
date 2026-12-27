import Rules.FriendlyRequestsTree

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem read_field {s b} (r : Reads (Source.view (snapshot s)) b) :
    s.now.lookup "tokens" = some (cells b.old) ∧
    s.now.lookup "adds" = some (cells b.plus) ∧
    s.now.lookup "removes" = some (cells b.minus) :=
  ⟨(Progress.window tokenAccess.1).symm.trans r.old,
    (Progress.window tokenAccess.2.1).symm.trans r.plus,
    (Progress.window tokenAccess.2.2).symm.trans r.minus⟩

theorem tree_result {s m l b}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (scope : Scope s.now) (src : s.pc = pcAt "六友好")
    (edge : step program s l = .ok m) (mid : m.pc = pcAt "御神木提交")
    (r : Reads (Source.view (snapshot m)) b) :
    Requests (Invariant.entityPlaces m.now) b := by
  have row : Progress.rows "六友好" = [slot 0] := rfl
  have card : (slot 0).offer = .select ownerGroup (expr "G7.第六阶段") := rfl
  obtain ⟨n,x,u,node,env,tail,exec,bind,menu,has⟩ :=
    Progress.selected_at verified full src edge row card
  obtain ⟨g,out,args,exits,dest,bound,taken⟩ := crossed exec mid
  rw [bind] at bound
  cases bound
  rw [tree_guard (node ▸ exits) dest,node,env,List.append_nil] at taken
  have label : eval program.library (atPoint s 200) [("输入",x)] isTree = .ok (.b true) :=
    (and_yes taken).2
  have member := tree_labelled verified full menu has label
  have kept : ∀ k, stableField (slot 0) k → m.now.lookup k = s.now.lookup k :=
    fun k ok => Progress.kept_field exec (show stableField n.node k by rw [node]; exact ok)
  have roster : grant program.schema 200 .now "roster" = some (.many .seq castT) := by decide +kernel
  have view := scope_at (s := s) scope roster (by decide +kernel) (by decide +kernel)
  obtain ⟨old,plus,minus⟩ := read_field r
  have read : (atPoint s 200).now.lookup "tokens" = some (cells b.old) :=
    (Progress.window (s := s) (pt := 200) (t := Stock.submitT) (by decide +kernel)).trans
      ((kept _ (by decide +kernel)).symm.trans old)
  obtain ⟨target,kind,present,good,positive,rfl⟩ :=
    tree_row view read (real_sample verified full).tree ⟨_,_,_,rfl,member⟩
  have lift : ∀ k term xs, singleWrite (slot 0) k (.cond isTree term (f k)) →
      m.now.lookup k = some (cells xs) →
      eval program.library (atPoint s 200) [("输入",treeLabel target kind)] term = .ok (cells xs) := by
    intro k term xs ok written
    obtain ⟨one,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨val,ev,look⟩ := simple_lookup exec bind (by rw [node]; exact List.isEmpty_iff.mp one)
      (show (k,E.cond isTree term (f k)) ∈ n.node.effect.patch by
        rw [node]; exact Agree.containsWrite_mem hit)
    rw [written] at look
    cases look
    rw [node,env,List.append_nil] at ev
    change eval program.library (atPoint s 200) _ _ = _ at ev
    rw [Death.eval_cond label,if_pos rfl] at ev
    exact ev
  have names : (atPoint s 200).now.lookup "roster" = m.now.lookup "roster" :=
    (visible_lookup roster _).trans (kept _ (by decide +kernel)).symm
  rw [← places_same names]
  exact tree_moves view (roster_at full roster) present good
    (lift _ _ _ (by decide +kernel) plus) (lift _ _ _ (by decide +kernel) minus)
    ⟨rfl,rfl⟩ positive

theorem tree_ready {c first s b}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s)
    (scope : ∀ t, Reach program first t → Scope t.now)
    (pc : s.pc = pcAt "御神木提交") (r : Reads (Source.view (snapshot s)) b) :
    Requests (Invariant.entityPlaces s.now) b := by
  cases reach with
  | initial =>
    exact False.elim ((by decide : "首队长" ≠ "御神木提交") (same_pc ((initial_pc init).symm.trans pc)))
  | extend prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit verified init prior edge
    have mem : n.node ∈ incoming "御神木提交" := List.mem_filter.mpr ⟨e.mem,
      List.any_eq_true.mpr ⟨_,e.entry,by simp only [reaches,e.jump pc];rfl⟩⟩
    rw [show incoming "御神木提交" = [slot 0] by rfl,List.mem_singleton] at mem
    have src := e.pc
    rw [mem] at src
    exact tree_result verified (Invariant.reachable_layout init prior).1 (scope _ prior) src edge pc r

end Rule.Ledger.Friend
