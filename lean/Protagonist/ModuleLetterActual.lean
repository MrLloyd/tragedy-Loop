import Protagonist.ModuleLetterEmit

/-! 对同一条历史的全部授权列反查同一次抽取，允许任一席缺席。 -/
namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Casting Rule.Event.Evidence
open Joint.ModuleSupport.Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {j : Lean.Json} {root s t u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {r : Read}

theorem at_four (mem : n.node ∈ Round.program.nodes) (pt : n.node.point = 4) :
    n.node.effect.messages = .call "LL.字母消息" Flow.x ∧
    ("letters",E.call "LL.分配" Flow.x) ∈ n.node.effect.patch ∧
    n.node.effect.exits = Flow.next "商议" := by
  have only : Round.program.nodes.filter (·.point == 4) = [Rule.Progress.row "字母" 0] := rfl
  have hit : n.node ∈ Round.program.nodes.filter (·.point == 4) :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr pt⟩
  rw [only,List.mem_singleton] at hit
  rw [hit]
  exact ⟨rfl,List.mem_cons_self ..,rfl⟩

theorem on_receipt (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (run : execute Round.program s n l = .ok u) (h : FromStep s n l ms env mid raw old post wire)
    (mem : r ∈ slice s a ms) (kind : r.kind = "字母") :
    locked u ∧ ∃ xs ∈ Finale.orders.map Prod.snd, u.now.lookup "letters" = some (Texts xs) ∧
      ∃ k, r.msg.2 = [k] ∧ a.toNat?.bind (xs[·]?) = some k := by
  obtain ⟨pos,m,oldMem,reader,_,args⟩ := Tagged.letter init pre h mem kind
  obtain ⟨expression,patch,exits⟩ := at_four h.node pos
  constructor
  · obtain ⟨_,g,out,_,m,_,land⟩ := Agree.taken_exit run
    have tail : n.tail = [] := by
      rcases (Finale.round_prefix init pre).2 with ⟨k,pc⟩|⟨_,_,done⟩
      · exact (resolve_necessary Invariant.installed_verify (Invariant.reachable_layout init pre).1
          (normalized_at pc norm)).2.2.1
      · simp [normalize,done] at norm
    rw [exits,Flow.next,List.mem_singleton] at m
    cases m
    rw [tail] at land
    have dest : u.pc = pcAt "商议" := (Except.ok.inj land).symm
    unfold locked
    rw [dest]
    exact ⟨by decide,by decide,by decide,fun bad => False.elim ((by decide : pcAt "商议" ≠ pcAt "手下初区") bad)⟩
  · obtain ⟨bound,bind,rfl⟩ := h.values
    obtain ⟨before,inter,value,preWrites,first,selected,saved⟩ := commit_lookup run bind patch
    obtain ⟨writes,prior,installed⟩ := h.before
    rw [preWrites] at prior
    cases prior
    rw [first] at installed
    cases installed
    have rawRead := h.read
    rw [expression] at rawRead
    obtain ⟨xs,rfl,latin,send⟩ := emitted selected rawRead h.decoded
    rw [send] at oldMem
    obtain ⟨k,seen,letter⟩ := correct oldMem reader
    exact ⟨xs,latin.resolve_left (by intro e;rw [e] at oldMem;contradiction),saved,
      k,args.symm.trans seen,letter⟩

theorem same_order (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (path : Reach Round.program root t) {seat k : String} (seen : (a,k) ∈ bySeat seat (visible t seat)) :
    ∃ xs ∈ Finale.orders.map Prod.snd, t.now.lookup "letters" = some (Texts xs) ∧
      a.toNat?.bind (xs[·]?) = some k := by
  obtain ⟨msg,present,parse⟩ := List.mem_filterMap.mp seen
  split at parse <;> try contradiction
  cases parse
  obtain ⟨pre,post,eq⟩ := List.append_of_mem present
  let letterMsg : Msg := ("字母",[k])
  let x : Read := ⟨0 + pre.length,pre.foldl Panel.step {},letterMsg,(pre.foldl Panel.step {}).step letterMsg⟩
  have atIndex : x ∈ records {} 0 (visible t a) :=
    (records_iff _ _ _ _).mpr ⟨_,_,_,eq,rfl⟩
  obtain ⟨s,u,n,l,ms,old,norm,lab,ran,sent,inSlice,after⟩ :=
    (active_reads (Finale.initial_control init).1 path _ _).mp atIndex
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init old norm lab sent
  obtain ⟨lock,xs,valid,lookup,b,who,known⟩ := on_receipt init old norm ran h inSlice rfl
  have later := tail init (.extend old (edge_iff.mpr ⟨_,norm,lab,ran⟩)) lock after
  exact ⟨xs,valid,later.2.2.trans lookup,by cases who;exact known⟩

theorem authorized_order {xs : List String} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (path : Reach Round.program root t) (q : Query) (v : Joint.View)
    (here : t.now.lookup "letters" = some (Texts xs)) :
    authorized (observed t q v) xs = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,k⟩ m
  obtain ⟨col,_,sent⟩ := List.mem_flatMap.mp m
  obtain ⟨order,_,lookup,read⟩ := same_order init path sent
  have eq : order = xs := by
    have same := Option.some.inj (lookup.symm.trans here)
    simp [Texts] at same
    have back := congrArg (List.map (fun | V.key _ k => k | _ => "")) same
    simpa [Function.comp_def] using back
  exact beq_iff_eq.mpr (eq ▸ read)

end Joint.ModuleSupport.Letters
