import Protagonist.PlotOffers
import Protagonist.PlotReach

/-! 使用同一个正式声明结果关联 point 53 写入的 pendingAct 与 adds。
    到 108 才能按原声明的完整加列回查，不借用其他行的密落点。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def addWrite := E.cond Round.isAct Rule.Ledger.Power.directAdd (f "adds")

theorem source_columns {k n} (atKey : k ∈ ["五任意","九任意"]) (only : Rule.Progress.rows k = [n]) :
    Agree.containsWrite n.effect.patch "adds" addWrite = true ∧
    (k = "五任意" ∨ stableField n "phase" = true) ∧ stableField n "day" = true ∧
    stableField n "loc" = true ∧ stableField n "dead" = true ∧
    stableField n "territory" = true ∧ stableField n "attached" = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atKey
  rcases atKey with rfl|rfl
  · have eq : n = Rule.Progress.row "五任意" 0 := List.cons.inj only.symm |>.1
    rw [eq]
    decide +kernel
  · have eq : n = Rule.Progress.row "九任意" 0 := List.cons.inj only.symm |>.1
    rw [eq]
    decide +kernel

theorem same_effect {s t n l x stamp effect plus}
    (run : execute Round.program s n l = .ok t)
    (bound : bindValues n.binding l.values = .ok [("输入",x)]) (env : n.env = [])
    (pre : columns n.node = true) (write : Agree.containsWrite n.node.effect.patch "adds" addWrite = true)
    (on : eval Round.program.library (view n.node.point s) [("输入",x)] Round.isAct = .ok (.b true))
    (call : eval Round.program.library (view n.node.point s) [("输入",x)]
      (E.call "G12.声明" Flow.x) = .ok (.pair stamp effect))
    (added : t.now.lookup "adds" = some plus) : ∃ tail, effect = .pair plus tail := by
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
  rw [addWrite,Death.eval_cond on,if_pos rfl,Rule.Ledger.Power.directAdd,
    E.first,eval.eq_4,E.second,eval.eq_4,same,call] at done
  rw [added] at look
  cases look
  cases effect <;> cases done
  exact ⟨_,rfl⟩

theorem given_add {s t k l plus}
    (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt k) (atKey : k ∈ ["五任意","九任意"])
    (edge : step Round.program s l = .ok t) (dest : t.pc = pcAt "任意提交")
    (added : t.now.lookup "adds" = some plus) :
    ∃ stamp x payload tail, t.now.lookup "pendingAct" = some stamp ∧
      eval actLib (view 0 s) [("_单位",.b true)] Round.powersTable = .ok payload ∧
      Has (.pair x (.pair stamp (.pair plus tail))) payload := by
  obtain ⟨node,single,offer,pre,write⟩ := charge_source atKey
  have plusWrite := (source_columns atKey single).1
  have member : node ∈ Round.program.nodes :=
    (List.mem_filter.mp (show node ∈ Rule.Progress.rows k from by rw [single]; simp)).1
  obtain ⟨n,x,u,atN,env,_,exec,bind,source,has⟩ := selected_at verified full pc edge single offer
  obtain ⟨_,g,out,hit,mem,cond,land⟩ := Agree.taken_exit exec
  rw [bind] at hit
  cases hit
  rw [dest] at land
  rw [← atN] at member pre write source plusWrite
  have shape := Agree.landing member mem land
  have guard : sameE g Round.isAct = true := (Bool.and_eq_true_iff.mp shape).1
  rw [sameE_eq guard,env,List.append_nil] at cond
  obtain ⟨_,menu,seen⟩ := action_present source has cond
  obtain ⟨_,_,enable,available⟩ := menu_witness menu seen
  obtain ⟨stamp,effect,call,look⟩ := active_stamp exec bind env pre write cond
  obtain ⟨tail,rfl⟩ := same_effect exec bind env pre plusWrite cond call added
  rw [← any_view member]
  exact ⟨stamp,x,_,tail,look,enable,acted_entry enable available call⟩

/-- 发动至提交前，原点及附着、领地未改。 -/
structure BeforeCommit (s t : State) : Prop where
  location : t.now.lookup "loc" = s.now.lookup "loc"
  life : t.now.lookup "dead" = s.now.lookup "dead"
  territory : t.now.lookup "territory" = s.now.lookup "territory"
  attached : t.now.lookup "attached" = s.now.lookup "attached"

/-- 见证是同一原史的真实前一状态，且不是套用某个任意的表项。 -/
theorem pending_issued {c first t z d plus}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first t) (pc : t.pc = pcAt "任意提交")
    (fs : FSSelection t.now)
    (day : t.now.lookup "day" = some (.n d))
    (phase : t.now.lookup "phase" = some (.key "文本" "5"))
    (ok : z ∈ boardNames) (added : t.now.lookup "adds" = some plus) (credit : Adds z plus) :
    ∃ s l k, Reach Round.program first s ∧ step Round.program s l = .ok t ∧
      s.pc = pcAt "五任意" ∧ BeforeCommit s t ∧
      t.now.lookup "pendingAct" = some (Source.stamp k d) ∧ Issued (view 0 s) z k := by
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
    have scope := Rule.Ledger.active_scope init prev (Position.reachable_position init prev)
    have actual : Rule.Ledger.Scope (view 0 s).now :=
      scope.same (window (t:=seqT castT) (by decide +kernel))
        (window (t:=seqT locT) (by decide +kernel))
        (window (t:=seqT cardT) (by decide +kernel))
    have fixed (name : String) (typ : Ty) (read : grant Round.program.schema 0 .now name = some typ)
        (configured : name ∈ Casting.layout.map Prod.fst) :
        (view 0 s).now.lookup name = t.now.lookup name :=
      (window read).trans (Invariant.write_locked (p:=Round.program)
        (Invariant.no_config_write _ _ _ configured) step).symm
    have same : FSSelection (view 0 s).now := by
      simp only [FSSelection,Invariant.items,
        fixed "y" ruleT (by decide +kernel) (by decide),
        fixed "x" (seqT ruleT) (by decide +kernel) (by decide)]
      exact fs
    obtain ⟨stamp,x,payload,tail,mark,run,member⟩ :=
      given_add verified (Invariant.reachable_layout init prev).1 e.pc shape.1 step pc added
    have whenAt : (view 0 s).now.lookup "day" = some (.n d) :=
      (window (t:=.nat) (by decide +kernel)).trans ((e.unchanged date).symm.trans day)
    have on : (view 0 s).now.lookup "phase" = some (.key "文本" "5") :=
      (window (t:=Casting.textT) (by decide +kernel)).trans (at_five verified init prev pcFive)
    obtain ⟨k,rfl,issued⟩ := offer actual same ok credit whenAt on run member
    exact ⟨s,l,k,prev,step,pcFive,
      ⟨e.unchanged loc,e.unchanged dead,e.unchanged area,e.unchanged attached⟩,mark,issued⟩

end Joint.Plot
