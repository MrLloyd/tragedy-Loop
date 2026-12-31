import Protagonist.PlotBook
import Rules.Position
import Rules.PowerRequests

/-! 从任意提交的真实入边反推 G12 选中行。先由正式声明得到印记和表内行，
    再用行的唯一签发者排除同名的其他来源。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

theorem stamp_is_owner {s who d k label data}
    (h : NewRow s [who] (.pair label (.pair (Source.stamp k d) data))) :
    who = .key "文本" k.owner ∧ s.now.lookup "phase" = some (.key "文本" "5") := by
  obtain ⟨_,_,_,e,day,phase,_,stage,member,_⟩ := h
  cases e
  obtain ⟨x,xIn,keys⟩ := List.mem_flatMap.mp member
  have eq := List.mem_singleton.mp xIn
  obtain ⟨_,_,id⟩ := List.mem_map.mp keys
  unfold Source.stamp receipt at id
  cases id
  exact ⟨eq.symm,stage⟩

theorem rule_row {s env out label d data}
    (run : eval actLib s env (Round.powers "发动条文" selected byRule) = .ok out)
    (seen : Has (.pair label (.pair (Source.rumour.stamp d) data)) out) :
    Unspent s.now .rumour d := by
  obtain ⟨_,x,u,_,_,_,select,mem⟩ := Rule.Ledger.Power.flat_member run seen
  let localEnv := ("发动条文",x)::("累计." ++ "发动条文",u)::env
  have read (z) (v : eval actLib s localEnv (text (Casting.v "发动条文")) = .ok z) :
      textOf x = z := by
    simp only [localEnv,text,Casting.v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,
      if_true,need,Bind.bind,Except.bind] at v
    simp only [textOf,v]
  have recognizes : Recognized actLib s [textOf x] localEnv (text (v "发动条文")) :=
    fun z ok => List.mem_singleton.mpr (read z ok).symm
  have entry := inspect_rows (by decide) recognizes (by intro _ h; cases h) permits.2.1 select mem
  obtain ⟨name,stage⟩ := stamp_is_owner entry
  have owner : eval actLib s localEnv (text (v "发动条文")) = .ok (.key "文本" "FS.R6") := by
    simp only [localEnv,text,Casting.v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,
      if_true,need,Bind.bind,Except.bind]
    unfold textOf at name
    cases e : Unary.apply .text x <;> simp [e,Source.owner] at name ⊢
    exact name
  have five : eval actLib s localEnv Round.five = .ok (.b true) := by
    simp [Round.five,E.eq,eval.eq_5,field_now stage,txt,E.key,eval.eq_1,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply]
  unfold byRule at select
  rw [Death.eval_cond five,if_pos rfl] at select
  exact unspent_r6 owner select mem d

theorem charged_r6 {s env out label d data}
    (scope : Rule.Ledger.Scope s.now)
    (run : eval actLib s env Round.powersTable = .ok out)
    (seen : Has (.pair label (.pair (Source.rumour.stamp d) data)) out) :
    Unspent s.now .rumour d := by
  rw [table_parts] at run
  rcases Agree.from_cat run seen with ⟨_,a,m⟩|⟨_,b,h⟩
  · have recognized : Recognized actLib s [.key "文本" "丧尸"] env (txt "丧尸") := by
      intro x val
      rw [txt,E.key,eval.eq_1] at val
      cases val
      exact List.mem_singleton_self _
    have row := inspect_rows (by decide) recognized (by intro _ h; cases h) permits.2.2 a m
    have bad := (stamp_is_owner row).1
    simp [Source.owner] at bad
  rcases Agree.from_cat b h with ⟨_,c,m⟩|⟨_,r,h⟩
  · exact rule_row c m
  rcases Agree.from_cat r h with ⟨_,a,m⟩|⟨_,f,h⟩
  · obtain ⟨_,x,w,_,liv,inside,powers,mem⟩ := Rule.Ledger.Power.flat_member a m
    have link : Rule.Ledger.LiveLink actLib := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨card,listed,rfl⟩ := scope.crew.listed _ (Rule.Ledger.in_play link scope liv inside)
    have recognized : Recognized actLib s [.key "文本" card]
        (("操作者",.key "卡" card)::("累计." ++ "操作者",w)::env) (text (v "操作者")) := by
      intro x v
      rw [text,eval.eq_4,Casting.v,eval.eq_2] at v
      cases v
      exact List.mem_singleton_self _
    have row := inspect_rows (by decide) recognized (by intro _ h; cases h) permits.1 powers mem
    have bad := V.key.inj (stamp_is_owner row).1
    have other : "FS.R6" ∉ characterNames := by decide
    have name : card = "FS.R6" := bad.2
    exact False.elim (other (name ▸ listed))
  · exact False.elim (Rule.Ledger.Power.void f h)

def sourceCheck (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump j => j != "任意提交" ||
      (["五任意","九任意"].contains n.key && stableField n "actDone")
  | _ => true

theorem source_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => sourceCheck n (target e.2))) = true := by decide +kernel

/-- 进入 108 的真实边给出完整待交印记。这里没有向调用者索取 fresh 或 actDone 的假设。 -/
theorem pending_unspent {c first s d k}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt "任意提交")
    (mark : s.now.lookup "pendingAct" = some (Source.stamp k d)) : Unspent s.now k d := by
  cases reach with
  | initial =>
    have bad := same_pc (pc.symm.trans (Finale.initial_control init).2)
    exact False.elim ((by decide : "任意提交" ≠ "首队长") bad)
  | @extend u t l prev step =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev step
    have shape : sourceCheck n.node (target out) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp source_graph _ e.mem) (g,out) e.entry
    simp only [e.jump pc,sourceCheck,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
      List.contains_iff_mem] at shape
    unfold Unspent
    simp only [Invariant.items,e.unchanged shape.2]
    cases k with
    | master a =>
      obtain ⟨_,post,_,used⟩ := new_act verified init prev (reachable_within init prev)
        e.pc shape.1 step pc
      rw [mark] at post
      cases post
      intro old same
      change old = d at same
      subst old
      exact used
    | rumour =>
      obtain ⟨node,mem,_,_,_,_,post,rows,item⟩ :=
        charged verified (Invariant.reachable_layout init prev).1 e.pc shape.1 step pc
      rw [mark] at post
      cases post
      rw [any_view mem] at rows
      have scope := Rule.Ledger.active_scope init prev (Position.reachable_position init prev)
      have actual : Rule.Ledger.Scope (view 0 u).now :=
        scope.same (window (t:=seqT castT) (by decide +kernel))
          (window (t:=seqT locT) (by decide +kernel))
          (window (t:=seqT cardT) (by decide +kernel))
      have free := charged_r6 actual rows item
      have read : (view 0 u).now.lookup "actDone" = u.now.lookup "actDone" :=
        window (t:=seqT Round.stampT) (by decide +kernel)
      simpa only [Unspent,Invariant.items,read] using free

end Joint.Plot
