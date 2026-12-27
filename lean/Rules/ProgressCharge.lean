import Rules.ProgressPurchase

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def actionQuery (k : String) :=
  Round.endOption.cat (if k == "五任意" then Round.actMenu.cat Friendly.fiveMenu else Round.actMenu)

def stampWrite := E.cond Round.isAct (E.call "G12.声明" Flow.x).first (f "pendingAct")

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem charge_source {k} (atKey : k ∈ ["五任意","九任意"]) :
    ∃ n, rows k = [n] ∧ n.offer = .select History.author (actionQuery k) ∧
      columns n = true ∧ Agree.containsWrite n.effect.patch "pendingAct" stampWrite = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atKey
  rcases atKey with rfl|rfl
  · exact ⟨row "五任意" 0,rfl,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨row "九任意" 0,rfl,rfl,by decide +kernel,by decide +kernel⟩

theorem action_present {s k x items}
    (query : eval Round.program.library s [] (actionQuery k) = .ok items) (seen : Has x items)
    (label : eval Round.program.library s [("输入",x)] Round.isAct = .ok (.b true)) :
    ∃ u, eval Round.program.library s [] Round.actMenu = .ok u ∧ Has x u := by
  change eval _ _ _ (tagExpr "能力") = _ at label
  rcases Agree.from_cat query seen with ⟨_,l,lh⟩|⟨out,r,rh⟩
  · rw [tag_value (end_label l lh)] at label
    simp at label
  split at r
  · rcases Agree.from_cat r rh with ⟨_,hit,m⟩|⟨_,hit,m⟩
    · exact ⟨_,hit,m⟩
    rw [tag_value (friend_label hit m)] at label
    simp at label
  · exact ⟨_,r,rh⟩

theorem active_stamp {s t n l x}
    (run : execute Round.program s n l = .ok t)
    (bound : bindValues n.binding l.values = .ok [("输入",x)]) (env : n.env = [])
    (pre : columns n.node = true)
    (write : Agree.containsWrite n.node.effect.patch "pendingAct" stampWrite = true)
    (on : eval Round.program.library (view n.node.point s) [("输入",x)] Round.isAct = .ok (.b true)) :
    ∃ stamp effect, eval Round.program.library (view n.node.point s) [("输入",x)]
      (E.call "G12.声明" Flow.x) = .ok (.pair stamp effect) ∧
      t.now.lookup "pendingAct" = some stamp := by
  obtain ⟨before,mid,val,prep,inst,done,look⟩ := commit_lookup run bound (Agree.containsWrite_mem write)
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
  rw [stampWrite,Death.eval_cond on,if_pos rfl,E.first,eval.eq_4,same] at done
  obtain ⟨u,call,project⟩ := ok_bind done
  cases u <;> try contradiction
  cases project
  exact ⟨_,_,call,look⟩

theorem charged {s t k l}
    (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt k) (atKey : k ∈ ["五任意","九任意"])
    (edge : step Round.program s l = .ok t) (dest : t.pc = pcAt "任意提交") :
    ∃ n : Node, n ∈ Round.program.nodes ∧ ∃ stamp x payload effect,
      t.now.lookup "pendingAct" = some stamp ∧
      eval actLib (view n.point s) [("_单位",.b true)] Round.powersTable = .ok payload ∧
      Has (.pair x (.pair stamp effect)) payload := by
  obtain ⟨node,single,offer,pre,write⟩ := charge_source atKey
  have member : node ∈ Round.program.nodes :=
    (List.mem_filter.mp (show node ∈ rows k from by rw [single]; simp)).1
  obtain ⟨n,x,u,atN,env,_,exec,bind,source,has⟩ := selected_at verified full pc edge single offer
  obtain ⟨_,g,out,hit,mem,cond,land⟩ := Agree.taken_exit exec
  rw [bind] at hit
  cases hit
  rw [dest] at land
  rw [← atN] at member pre write source
  have shape := Agree.landing member mem land
  have guard : sameE g Round.isAct = true := (Bool.and_eq_true_iff.mp shape).1
  rw [sameE_eq guard,env,List.append_nil] at cond
  obtain ⟨_,menu,seen⟩ := action_present source has cond
  obtain ⟨_,_,enable,available⟩ := menu_witness menu seen
  obtain ⟨stamp,effect,call,look⟩ := active_stamp exec bind env pre write cond
  exact ⟨_,member,stamp,x,_,effect,look,enable,acted_entry enable available call⟩

end Rule.Progress
