import Inverse.RetuneFrame

/-! 从实际输入域与守卫到预写入、同批提交、退出及公开消息的逐边模拟。 -/
namespace Inverse.Retune
open Rule Rule.Machine Rule.Space.Cost Rule.Control OpeningReads

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

def addresses := ["首队长","轮前","手下初区","字母","商议","复原"]

private theorem suffix : (Round.program.nodes.drop Flow.start.length).all
    (fun n => !addresses.contains n.key) = true := by decide +kernel

private theorem isOpening {n : Node} (m : n ∈ Round.program.nodes) (h : n.key ∈ addresses) :
    n ∈ openingNodes := by
  have f : n ∈ Round.program.nodes.take Flow.start.length ++
      Round.program.nodes.drop Flow.start.length := by rw [List.take_append_drop]; exact m
  rcases List.mem_append.mp f with g | g
  · exact g
  · have no := List.all_eq_true.mp suffix n g
    simp [h] at no

private def inputs : Offer → List E
  | .auto => []
  | .select g xs => [g,xs]
  | .draw xs => [xs]
  | .matchRows g w l r => [g,w,l,r]
  | .words g w xs => [g,w,xs]

private theorem input_term {n : Node} {e : E} (m : e ∈ inputs n.offer) : e ∈ nodeTerms n := by
  unfold nodeTerms
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  cases he : n.offer <;> rw [he] at m <;> exact m

private theorem offer_eq {s t : State} (eq : StateEq s t) {n : Node} (hn : n ∈ openingNodes)
    (env : Row) :
    bindOffer Round.program.library (view (snapshot s) n.point) env n.offer =
      bindOffer Round.program.library (view (snapshot t) n.point) env n.offer := by
  have same := fun e (h : e ∈ inputs n.offer) => eq.frame.node hn (input_term h) env
  generalize n.offer = o at same ⊢
  cases o with
  | auto => rfl
  | select g xs => simp only [bindOffer,same g (by simp [inputs]),same xs (by simp [inputs])]
  | draw xs => simp only [bindOffer,same xs (by simp [inputs])]
  | matchRows g w l r =>
    simp only [bindOffer,same g (by simp [inputs]),same w (by simp [inputs]),
      same l (by simp [inputs]),same r (by simp [inputs])]
  | words g w xs =>
    simp only [bindOffer,same g (by simp [inputs]),same w (by simp [inputs]),same xs (by simp [inputs])]

private theorem guard_eq {s t : State} (eq : StateEq s t) (f : Frame) (hk : f.address ∈ addresses) :
    let tests := Round.program.nodes.filter (·.key == f.address)
    tests.filterM (fun n => do
      truth (← eval Round.program.library (view (snapshot s) n.point) f.env n.guard)) =
    tests.filterM (fun n => do
      truth (← eval Round.program.library (view (snapshot t) n.point) f.env n.guard)) := by
  apply filterM_eq
  intro n hn
  obtain ⟨mem,key⟩ := List.mem_filter.mp hn
  have node := isOpening mem (by rwa [beq_iff_eq.mp key])
  rw [eq.frame.node node (e := n.guard) (by simp [nodeTerms])]

theorem bind_ok {α β : Type} {x : α} {a : Result α} {f : α → Result β} {y : β}
    (ha : a = .ok x) (h : f x = .ok y) : (a >>= f) = .ok y := by
  rw [ha]
  exact h

private theorem resolved {s t : State} (eq : StateEq s t) {f : Frame} (hk : f.address ∈ addresses)
    {tail : List Work} {n : Normal} (run : resolve Round.program s f tail = .ok n) :
    resolve Round.program t f tail = .ok n := by
  unfold resolve at run ⊢
  obtain ⟨bs,hbs,run⟩ := ok_bind run
  obtain ⟨node,hnode,run⟩ := ok_bind run
  obtain ⟨mem,key⟩ := List.mem_filter.mp (filter_subset hbs (unique_mem hnode))
  have hn := isOpening mem (by rwa [beq_iff_eq.mp key])
  have talk := eq.frame.node hn (e := node.talk) (by simp [nodeTerms]) f.env
  have input := offer_eq eq hn f.env
  have guards := guard_eq eq f hk
  unfold view at talk input guards
  apply bind_ok (guards.symm.trans hbs)
  apply bind_ok hnode
  simp only [← talk,← input]
  exact run

private theorem patch_eq {s t : Snapshot} (eq : FrameEq s t) {n : Node} (hn : n ∈ openingNodes)
    {xs : List (String × E)} (all : ∀ e ∈ xs, e.2 ∈ nodeTerms n) (env : Row) :
    xs.mapM (fun (k,x) => do return (k,← eval Round.program.library (view s n.point) env x)) =
    xs.mapM (fun (k,x) => do return (k,← eval Round.program.library (view t n.point) env x)) := by
  apply mapM_eq
  rintro ⟨k,x⟩ h
  simp only [eq.node hn (all (k,x) h) env]

private theorem patched {s t : State} (eq : StateEq s t) {n : Normal} (hn : n.node ∈ openingNodes)
    (env : Row) {raw : V} {u : Snapshot}
    (run : executePatch Round.program s n env = .ok (raw,u)) :
    ∃ v, executePatch Round.program t n env = .ok (raw,v) ∧ FrameEq u v := by
  unfold executePatch at run ⊢
  obtain ⟨pre,hpre,run⟩ := ok_bind run
  obtain ⟨mid,hmid,run⟩ := ok_bind run
  obtain ⟨m,hm,run⟩ := ok_bind run
  obtain ⟨patch,hpatch,run⟩ := ok_bind run
  obtain ⟨after,hafter,run⟩ := ok_bind run
  cases run
  obtain ⟨mid',hmid',hmids⟩ := eq.frame.install hmid
  obtain ⟨after',hafter',hafters⟩ := hmids.install hafter
  have preEq := patch_eq eq.frame hn (xs := n.node.effect.pre) (fun e he =>
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_append_left _ he)))) env
  have msgEq := hmids.node hn (e := n.node.effect.messages) (by simp [nodeTerms]) env
  have patchEq := patch_eq hmids hn (xs := n.node.effect.patch) (fun e he =>
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_append_right _ he)))) env
  unfold view at preEq msgEq patchEq
  refine ⟨after',?_,hafters⟩
  apply bind_ok (preEq.symm.trans hpre)
  apply bind_ok hmid'
  apply bind_ok (msgEq.symm.trans hm)
  apply bind_ok (patchEq.symm.trans hpatch)
  apply bind_ok hafter'
  rfl

private theorem exit_eq {s t : State} (eq : StateEq s t) {n : Node}
    (hn : n ∈ openingNodes) (env : Row) :
    n.effect.exits.filterM (fun (g,_) => do
      truth (← eval Round.program.library (view (snapshot s) n.point) env g)) =
    n.effect.exits.filterM (fun (g,_) => do
      truth (← eval Round.program.library (view (snapshot t) n.point) env g)) := by
  apply filterM_eq
  rintro ⟨g,e⟩ hg
  have he : g ∈ nodeTerms n :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hg,List.mem_cons_self⟩)
  simp only [eq.frame.node hn he env]

private theorem simple_exits : openingNodes.all (fun n =>
    n.effect.exits.all fun w => match w.2 with | .push _ => true | _ => false) = true := by
  decide +kernel

private theorem transfer_eq {s t : State} {n : Node} (hn : n ∈ openingNodes)
    {e : E × Exit} (he : e ∈ n.effect.exits) (env : Row) (tail : List Work) :
    transfer Round.program.library (view (snapshot s) n.point) env tail e.2 =
      transfer Round.program.library (view (snapshot t) n.point) env tail e.2 := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp simple_exits _ hn) e he
  cases hh : e.2 <;> rw [hh] at ok <;> first | contradiction | rfl

theorem execute_sim {s t : State} (eq : StateEq s t) {n : Normal} (hn : n.node ∈ openingNodes)
    {l : Label} {u : State} (run : execute Round.program s n l = .ok u) :
    ∃ v, execute Round.program t n l = .ok v ∧ StateEq u v := by
  unfold execute at run ⊢
  obtain ⟨bindings,hb,run⟩ := ok_bind run
  obtain ⟨⟨raw,updated⟩,hu,run⟩ := ok_bind run
  obtain ⟨exits,he,run⟩ := ok_bind run
  obtain ⟨⟨g,out⟩,hchoice,run⟩ := ok_bind run
  obtain ⟨pc,hpc,run⟩ := ok_bind run
  obtain ⟨value,hvalue,run⟩ := ok_bind run
  obtain ⟨ms,hms,run⟩ := ok_bind run
  cases run
  let env := bindings ++ n.env
  obtain ⟨after,ha,same⟩ := patched eq hn env hu
  have exitEq := exit_eq eq hn env
  have pcEq := transfer_eq (s := s) (t := t) hn (filter_subset he (unique_mem hchoice)) env n.tail
  have pubEq := same.expr n.node.point (e := Round.program.publish) List.mem_cons_self [("原消息",raw)]
  refine ⟨_,?_,eq.record same.now l ms pc⟩
  apply bind_ok hb
  apply bind_ok ha
  apply bind_ok (exitEq.symm.trans he)
  apply bind_ok hchoice
  apply bind_ok (pcEq.symm.trans hpc)
  apply bind_ok (pubEq.symm.trans hvalue)
  apply bind_ok hms
  rfl

/-- 同一原始标签在正式程序上仍然可行。游标、逐条消息与其余字段继续相同。 -/
theorem step_sim {s t u : State} {k : String} {l : Label} (eq : StateEq s t)
    (pc : s.pc = pcAt k) (hk : k ∈ addresses) (edge : step Round.program s l = .ok u) :
    ∃ v, step Round.program t l = .ok v ∧ StateEq u v := by
  obtain ⟨n,hn,hl,he⟩ := edge_iff.mp edge
  obtain ⟨f,hf,hm,hkey,_⟩ := normalized_offer hn
  have resolved' : resolve Round.program s ⟨k,[]⟩ [] = .ok n := by
    cases h : resolve Round.program s ⟨k,[]⟩ [] <;>
      simp [normalize,pc,pcAt,h,Except.map] at hn
    rw [hn]
  rw [pc] at hf
  have key : f.address = k := by
    simp only [pcAt,Cursor.live.injEq,Work.run.injEq] at hf
    exact congrArg Frame.address hf.1.symm
  have isNode := isOpening hm (by rwa [hkey,key])
  have norm : normalize Round.program t = .ok (some n) := by
    have hr := resolved eq (f := ⟨k,[]⟩) hk resolved'
    simp [normalize,← eq.pc,pc,pcAt,hr,Except.map]
  obtain ⟨v,hv,same⟩ := execute_sim eq isNode he
  exact ⟨v,edge_iff.mpr ⟨n,norm,hl,hv⟩,same⟩

end Inverse.Retune
