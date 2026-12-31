import Protagonist.SlotPriorForced

/-! 任意提交扣列回到同一条正式 G12 声明。只查 ⑤ 的规则及角色表，
    检查叙述者的移交从角色注入，排除⑨丧尸调拨。 -/
namespace Joint.SlotPrior
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round
  Joint.Plot
set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

theorem actor_debit {lib s env z a area out}
    (ok : z ∈ boardNames)
    (run : eval lib s env (everyTarget a area) = .ok out) : NoDebits z out := by
  intro x mem
  simp only [Round.everyTarget,Round.together,List.foldr_cons,List.foldr_nil] at run
  rcases Agree.from_cat run mem with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
    exact debit_empty (Agree.one_run one found)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
    exact debit_empty (Agree.one_run one found)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,body,h⟩ := flat_member e m
    rcases Agree.from_cat body h with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact debit_empty (Agree.one_run (clean e m).2 m)
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact debit_empty (Agree.one_run (clean e m).2 m)
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
      exact debit_empty (Agree.one_run one found)
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
      exact debit_empty (Agree.one_run one found)
    · exact False.elim (Rule.Ledger.Power.void e m)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member (clean e m).2 m
    obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member e m
    obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member e m
    exact debit_card ok (Agree.one_run one found)
  · exact False.elim (Rule.Ledger.Power.void e m)

theorem decline {s env out z}
    (ok : z ∈ boardNames) (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (run : eval actLib s env Round.powersTable = .ok out) : NoDebits z out := by
  intro x seen
  rw [table_parts] at run
  rcases Agree.from_cat run seen with ⟨_,a,m⟩|⟨_,b,h⟩
  · have guard := (clean a m).1
    rw [no,eval.eq_4,at_five_table phase] at guard
    simp [Bind.bind,Except.bind,Unary.apply] at guard
  rcases Agree.from_cat b h with ⟨_,c,m⟩|⟨_,r,h⟩
  · obtain ⟨_,_,_,_,_,_,body,m⟩ := flat_member c m
    unfold byRule at body
    rw [Death.eval_cond (at_five_table phase),if_pos rfl] at body
    obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member body m
    exact debit_empty (Agree.one_run (clean one found).2 found)
  rcases Agree.from_cat r h with ⟨_,a,m⟩|⟨_,f,h⟩
  · obtain ⟨_,_,_,_,_,_,powers,mem⟩ := flat_member a m
    obtain ⟨_,_,_,_,_,_,item,h⟩ := flat_member powers mem
    rw [Death.eval_cond (at_five_table phase),if_pos rfl] at item
    exact actor_debit ok item _ h
  · exact False.elim (Rule.Ledger.Power.void f h)

def takeWrite := E.cond Round.isAct Rule.Ledger.Power.directTake (f "removes")

theorem debit_effect {s t n l x stamp effect minus}
    (run : execute Round.program s n l = .ok t)
    (bound : bindValues n.binding l.values = .ok [("输入",x)]) (env : n.env = [])
    (pre : columns n.node = true) (write : Agree.containsWrite n.node.effect.patch "removes" takeWrite = true)
    (on : eval Round.program.library (view n.node.point s) [("输入",x)] Round.isAct = .ok (.b true))
    (call : eval Round.program.library (view n.node.point s) [("输入",x)]
      (E.call "G12.声明" Flow.x) = .ok (.pair stamp effect))
    (added : t.now.lookup "removes" = some minus) : ∃ x tail, effect = .pair x (.pair minus tail) := by
  obtain ⟨_,mid,_,prep,inst,done,look⟩ := commit_lookup run bound (Agree.containsWrite_mem write)
  rw [env,List.append_nil] at done
  have frame : Compatible n.node s (restrict Round.program.schema n.node.point mid) := by
    intro k ne
    apply Friendly.Evidence.Phase.lifted
    apply (install_frame inst).2.2 k
    left
    rw [writes_names (p := Round.program) (n := n.node) (s := snapshot s)
      (env := [("输入",x)] ++ n.env) prep]
    intro h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact ne (beq_iff_eq.mp (List.all_eq_true.mp pre _ mem))
  have same := price_frame [("输入",x)] frame (by simp only [view,restrict,(install_frame inst).2.1]) rfl
  rw [Agree.act_fixed _ _ (restrict Round.program.schema n.node.point mid)] at on
  rw [takeWrite,Death.eval_cond on,if_pos rfl,Rule.Ledger.Power.directTake,
    E.first,eval.eq_4,E.second,eval.eq_4,E.second,eval.eq_4,same,call] at done
  rw [added] at look
  cases look
  cases effect <;> try contradiction
  rename_i x rest
  cases rest <;> cases done
  exact ⟨_,_,rfl⟩

theorem given_debit {s t k l minus}
    (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt k) (atKey : k ∈ ["五任意","九任意"])
    (edge : step Round.program s l = .ok t) (dest : t.pc = pcAt "任意提交")
    (added : t.now.lookup "removes" = some minus) :
    ∃ stamp x payload y tail, t.now.lookup "pendingAct" = some stamp ∧
      eval actLib (view 0 s) [("_单位",.b true)] Round.powersTable = .ok payload ∧
      Has (.pair x (.pair stamp (.pair y (.pair minus tail)))) payload := by
  obtain ⟨node,single,offer,pre,write⟩ := charge_source atKey
  have minusWrite : Agree.containsWrite node.effect.patch "removes" takeWrite = true := by
    have eq : node = Rule.Progress.row k 0 := by
      simp [Rule.Progress.row,single]
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atKey
    rcases atKey with rfl|rfl <;> decide +kernel
  have member : node ∈ Round.program.nodes :=
    (List.mem_filter.mp (show node ∈ Rule.Progress.rows k from by rw [single]; simp)).1
  obtain ⟨n,x,u,atN,env,_,exec,bind,source,has⟩ := selected_at verified full pc edge single offer
  obtain ⟨_,g,out,hit,mem,cond,land⟩ := Agree.taken_exit exec
  rw [bind] at hit
  cases hit
  rw [dest] at land
  rw [← atN] at member pre write source minusWrite
  have shape := Agree.landing member mem land
  have guard : sameE g Round.isAct = true := (Bool.and_eq_true_iff.mp shape).1
  rw [sameE_eq guard,env,List.append_nil] at cond
  obtain ⟨_,menu,seen⟩ := action_present source has cond
  obtain ⟨_,_,enable,available⟩ := menu_witness menu seen
  obtain ⟨stamp,effect,call,look⟩ := active_stamp exec bind env pre write cond
  obtain ⟨y,tail,rfl⟩ := debit_effect exec bind env pre minusWrite cond call added
  rw [← any_view member]
  exact ⟨stamp,x,_,y,tail,look,enable,acted_entry enable available call⟩


theorem direct_cost {c first t z minus}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first t) (pc : t.pc = pcAt "任意提交")
    (phase : t.now.lookup "phase" = some (.key "文本" "5"))
    (ok : z ∈ boardNames) (taken : t.now.lookup "removes" = some minus) :
    ¬ Adds z minus := by
  cases reach with
  | initial =>
    exact False.elim ((by decide : "任意提交" ≠ "首队长")
      (same_pc (pc.symm.trans (Finale.initial_control init).2)))
  | @extend s t l prev step =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev step
    have shape : sourceCheck n.node (target out) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp source_graph _ e.mem) (g,out) e.entry
    simp only [e.jump pc,sourceCheck,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
      List.contains_iff_mem] at shape
    obtain ⟨node,single,_⟩ := charge_source shape.1
    have seen : n.node ∈ Rule.Progress.rows n.node.key := List.mem_filter.mpr ⟨e.mem,by simp⟩
    rw [single,List.mem_singleton] at seen
    rw [← seen] at single
    obtain ⟨_,stage,date,loc,dead,area,attached⟩ := source_columns shape.1 single
    have pcFive : s.pc = pcAt "五任意" := by
      rcases stage with key|fixed
      · exact e.pc.trans (congrArg pcAt key)
      have old := (e.unchanged fixed).symm.trans phase
      rcases (by simpa using shape.1 : n.node.key = "五任意" ∨ n.node.key = "九任意") with a|b
      · exact e.pc.trans (congrArg pcAt a)
      have night := at_nine verified init prev (e.pc.trans (congrArg pcAt b))
      rw [night] at old
      simp at old
    obtain ⟨_,_,_,_,_,_,run,member⟩ :=
      given_debit verified (Invariant.reachable_layout init prev).1 e.pc shape.1 step pc taken
    have on : (view 0 s).now.lookup "phase" = some (.key "文本" "5") :=
      (window (t:=Casting.textT) (by decide +kernel)).trans (at_five verified init prev pcFive)
    obtain ⟨_,_,_,_,_,eq,none⟩ := decline ok on run _ member
    cases eq
    exact none

end Joint.SlotPrior
