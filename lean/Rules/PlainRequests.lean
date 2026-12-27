import Rules.DeathRequests
import Rules.EventRequests

/-! G3 普通增加的逆向核对。只减的结算亦读取 adds，故沿实走边回溯至上次清空。
    需要选择的死时与事件段先固定请求，自动死时则在同一边内生成。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Machine Round Source Agree Event.Evidence
set_option maxRecDepth 28000
set_option maxHeartbeats 2500000

def clearedKeys := ["六提交","五任意","六友好","七愚者","减少提交","减少","六强制","五步尾",
  "六步尾","任意步尾","七完成后","余段复核","任意完成后","拒绝判定","妹妹内调","友好续行"]

def fiveAdds := E.cond isAct (E.call "G12.声明" Flow.x).second.first (f "adds")
def treeAdds := E.cond isAct (Friendly.tokenMove (Friendly.asCard (Friendly.argAt Flow.x.second 4))
    (Friendly.argAt Flow.x.second 5)) (f "adds")
def wizardAdds := E.cond Friendly.wantsRise (f "adds") Stock.noCounts

def noAction (g : E) :=
  sameE g isFriend || sameE g (both isEnd (empty (.call "LL.验锁" (txt "6")))) ||
  sameE g (both isEnd (no (empty (.call "LL.验锁" (txt "6"))))) ||
  sameE g (both (no isEnd) (both (no isAct) (.b true)))

def noRaise (g : E) :=
  sameE g (both (no Friendly.wantsRise) (.b true)) ||
  sameE g (both (no Friendly.wantsRise) (both (no Friendly.resumeOuter) (.b true)))

def vacant (n : Node) (g : E) :=
  has n "adds" Stock.noCounts ||
  (has n "adds" wizardAdds && n.effect.pre.isEmpty && noRaise g) ||
  (clearedKeys.contains n.key && (frame n "adds" ||
    (prior n "adds" && noAction g && (has n "adds" fiveAdds || has n "adds" treeAdds))))

def directKeys := ["轮初提交","感应提交","增加提交"] ++
  (List.range Event.stageCount).map (Event.address "七提交") ++ triggers.map (fun r => r.1 ++ "提交")
def explicitGains := (expr "G4.死时增").cat Dusk.sermonAdds
def implicitGains := (expr "G4.死时增").cat Stock.noCounts
def explicitWriter (n : Node) := (n.effect.patch.map Prod.fst).contains "adds" &&
  (["轮初强制","日初","增加"].contains n.key ||
   ((List.range Event.stageCount).map (Event.address "七段")).contains n.key ||
   (n.effect.pre.isEmpty && has n "adds" explicitGains))

def beforeBill (n : Node) (g : E) : Target → Bool
  | .done => true
  | .nested => false
  | .jump k => (!clearedKeys.contains k || vacant n g) && (!directKeys.contains k || explicitWriter n)

theorem checkedBills : program.nodes.all (fun n => n.effect.exits.all fun p =>
    beforeBill n p.1 (target p.2)) = true := by decide +kernel

theorem bill_landing {lib s env tail out n g k}
    (m : n ∈ program.nodes) (e : (g,out) ∈ n.effect.exits)
    (landed : Machine.transfer lib s env tail out = .ok (pcAt k)) :
    beforeBill n g (.jump k) = true := by
  have safe : beforeBill n g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checkedBills n m) (g,out) e
  match out with
  | .push (.unit ⟨_,[]⟩) => cases landed; exact safe
  | .endGame _ =>
    rw [Machine.transfer] at landed
    obtain ⟨_,_,h⟩ := ok_bind landed
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

theorem no_action {s env g} (pass : noAction g = true)
    (taken : eval program.library s env g = .ok (.b true))
    (act : eval program.library s env isAct = .ok (.b true)) : False := by
  simp only [noAction,Bool.or_eq_true] at pass
  rcases pass with ((a|a)|a)|a <;> rw [sameE_eq a] at taken
  · exact excludes_other (k := "友好") (by decide) act taken
  · exact excludes_other (k := "结束") (by decide) act (both_left taken)
  · exact excludes_other (k := "结束") (by decide) act (both_left taken)
  · have neq := absent_of_no (both_left (both_right taken))
    rw [act] at neq
    cases neq

theorem no_raise {s env g} (pass : noRaise g = true)
    (taken : eval program.library s env g = .ok (.b true)) :
    eval program.library s env Friendly.wantsRise = .ok (.b false) := by
  rcases Bool.or_eq_true_iff.mp pass with a|a <;> rw [sameE_eq a] at taken <;>
    exact absent_of_no (both_left taken)

def Blank (s : State) := s.now.lookup "adds" = some (cells [])

theorem still_blank {s t n l env g}
    (full : Complete program.schema (snapshot s)) (m : n.node ∈ program.nodes)
    (run : execute program s n l = .ok t) (bound : bindValues n.binding l.values = .ok env)
    (taken : eval program.library (view (snapshot s)) (env ++ n.env) g = .ok (.b true))
    (info : vacant n.node g = true) (past : n.node.key ∈ clearedKeys → Blank s) : Blank t := by
  simp only [vacant,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at info
  rcases info with (reset|⟨⟨wizard,zero⟩,ng⟩)|⟨old,fixed|⟨⟨prev,skip⟩,pending⟩⟩
  · obtain ⟨_,_,_,_,e,h⟩ := committed full m run bound reset
    rw [Stock.noCounts,E.empty,eval.eq_1] at e
    cases e
    exact h
  · obtain ⟨_,_,_,d,e,h⟩ := committed full m run bound wizard
    rw [← d.empty zero] at taken
    rw [wizardAdds,Death.eval_cond (no_raise ng taken),Stock.noCounts,E.empty,eval.eq_1] at e
    cases e
    exact h
  · exact (same_field run fixed).trans (past old)
  · have rows : ∃ x, has n.node "adds" (.cond isAct x (f "adds")) = true := by
      rcases pending with a|a
      · exact ⟨_,a⟩
      · exact ⟨_,a⟩
    obtain ⟨_,w⟩ := rows
    obtain ⟨_,_,_,d,e,h⟩ := committed full m run bound w
    rcases came_from e with ⟨act,_⟩ | ⟨_,keep⟩
    · exact False.elim (no_action skip taken ((act_fixed _ _ _ _).trans act))
    rw [f,eval.eq_3,readAt,view,restrict,visible_lookup tokenAccess.2.1,d.priorField _ prev] at keep
    exact h.trans ((need_hit keep).symm.trans (past old))

theorem blank_before {c first s}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) : ∀ k, s.pc = pcAt k → k ∈ clearedKeys → Blank s := by
  induction reach with
  | initial =>
    intro k pc into
    rw [(Finale.initial_control init).2] at pc
    cases pc
    exact False.elim ((by decide : "首队长" ∉ clearedKeys) into)
  | extend prev edge ih =>
    intro k pc into
    obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,_,m,_⟩ := normalized_offer norm
    obtain ⟨_,g,_,bound,hit,guard,land⟩ := taken_exit run
    rw [pc] at land
    have entry := (Bool.and_eq_true_iff.mp (bill_landing m hit land)).1
    have info : vacant n.node g = true := by
      simpa only [List.contains_iff_mem.mpr into,Bool.not_true,Bool.false_or] using entry
    rw [actual_view m] at guard
    exact still_blank (Invariant.reachable_layout init prev).1 m run bound guard info
      (ih _ (pc_key init prev norm))

theorem ordinary_before {c first s v}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pos : ∀ t, Reach program first t → Invariant.Position t.now)
    (look : s.now.lookup "adds" = some v) :
    ∀ k, s.pc = pcAt k → k ∈ directKeys → Certified s.now v := by
  cases reach with
  | initial =>
    intro k pc into
    rw [(Finale.initial_control init).2] at pc
    cases pc
    exact False.elim ((by decide : "首队长" ∉ directKeys) into)
  | @extend r t l prev edge =>
    intro k pc into
    obtain ⟨n,norm,valid,run⟩ := edge_iff.mp edge
    obtain ⟨_,_,m,_⟩ := normalized_offer norm
    obtain ⟨_,g,_,bound,hit,_,land⟩ := taken_exit run
    rw [pc] at land
    have entry := (Bool.and_eq_true_iff.mp (bill_landing m hit land)).2
    have info : explicitWriter n.node = true := by
      simpa only [List.contains_iff_mem.mpr into,Bool.not_true,Bool.false_or] using entry
    simp only [explicitWriter,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at info
    rcases info with ⟨write,(flow|event)|⟨zero,w⟩⟩
    · exact flow_issued init prev (pos _ prev) norm valid run flow write look
    · exact event_issued init prev (pos _ prev) norm valid run event write look
    obtain ⟨y,e,h⟩ := simple_lookup run bound (List.isEmpty_iff.mp zero) (containsWrite_mem w)
    cases Option.some.inj (h.symm.trans look)
    rw [actual_view m] at e
    have same := Invariant.write_locked (p := program)
      (Invariant.no_config_write _ _ "roster" (by decide)) edge
    have ready : Scope (view (snapshot r)).now := (active_scope init prev (pos _ prev)).current
    exact Opening.transfer ((visible_lookup shared_fields.1 _).trans same.symm)
      (Reaction.issued ready (.inr rfl) e)

end Rule.Ledger
