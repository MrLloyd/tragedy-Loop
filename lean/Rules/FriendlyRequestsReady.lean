import Rules.FriendlyRequestsStart

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem accepted_use {c first s xs}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (scope : ∀ t, Reach program first t → Scope t.now)
    (pc : s.pc = pcAt "友好发动")
    (tokens : s.now.lookup "tokens" = some (cells xs)) :
    Gift.Valid s (Approved (Invariant.entities s.now) xs) := by
  cases reach with
  | initial =>
    exact False.elim ((by decide : "首队长" ≠ "友好发动") (same_pc ((initial_pc init).symm.trans pc)))
  | @extend p s l prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit verified init prior edge
    have possible := incoming_of e pc
    obtain ⟨ro,st⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable_graph.2 _ possible)
    rw [show incoming "友好发动" = [slot 3,slot 4] by rfl] at possible
    have address : n.node.key = "拒绝判定" := by
      rcases List.mem_cons.mp possible with k|k
      · rw [k];rfl
      · rw [List.mem_singleton.mp k];rfl
    have point : p.pc = pcAt "拒绝判定" := e.pc.trans (congrArg pcAt address)
    rw [entities_same (e.unchanged ro)]
    refine response_or_keep (P := Approved (Invariant.entities p.now) xs) e.run e.bound e.mem (.inr address) ?_
    have old := (e.unchanged st).symm.trans tokens
    cases prior with
    | initial =>
      exact False.elim ((by decide : "首队长" ≠ "拒绝判定") (same_pc ((initial_pc init).symm.trans point)))
    | extend prev raw =>
      obtain ⟨_,_,_,_,declaration⟩ := transit verified init prev raw
      exact declaration_ok declaration (scope _ prev) point old

def grantsLib := after program.library "G7.增加"
def costsLib := after program.library "G7.扣除"
theorem same_debits (s env) :
    eval costsLib s env deductions = eval grantsLib s env deductions := by
  apply Friendly.Evidence.common
  have linked : deductions.links ⊆ ["F1.C"] := by decide +kernel
  intro k h
  rw [List.mem_singleton.mp (linked h)];rfl

theorem ordinary_ready {c first s b}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (scope : ∀ t, Reach program first t → Scope t.now)
    (stock : Ready s.now)
    (pc : s.pc = pcAt "友好提交") (r : Reads (Source.view (snapshot s)) b) :
    Requests (Invariant.entityPlaces s.now) b := by
  cases reach with
  | initial =>
    exact False.elim ((by decide : "首队长" ≠ "友好提交") (same_pc ((initial_pc init).symm.trans pc)))
  | @extend p s l prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit verified init prior edge
    have node := incoming_of e pc
    rw [issued,List.mem_singleton] at node
    have start := e.pc
    rw [node] at start
    obtain ⟨old,plus,minus⟩ := read_field r
    have unchanged := (e.unchanged (k := "tokens") (by rw [node];decide +kernel)).symm.trans old
    have full := (Invariant.reachable_layout init prior).1
    have valid := accepted_use verified init prior scope start unchanged
    obtain ⟨k,z,post,ps,use,legal⟩ :=
      extract_approved (lib := grantsLib) (env := unitEnv) valid full
    have ro : grant program.schema 202 .now "roster" = some (.many .seq castT) := by decide +kernel
    have read : (atPoint p 202).now.lookup "tokens" = some (cells b.old) :=
      (Progress.window (s := p) (pt := 202) (t := Stock.submitT) (by decide +kernel)).trans unchanged
    have same : (atPoint p 202).now.lookup "roster" = s.now.lookup "roster" :=
      (visible_lookup ro _).trans (e.unchanged (by rw [node];decide +kernel)).symm
    obtain ⟨view,roster⟩ := roster_live (scope _ prior) full ro (by decide +kernel) (by decide +kernel)
    have link : ListLink grantsLib := ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩
    have good := stock.with_old old
    rw [← places_same same] at good ⊢
    have crew : (atPoint p 202).now.lookup "roster" = p.now.lookup "roster" := visible_lookup ro _
    rw [← entities_same crew] at legal
    obtain ⟨_,earned,installed⟩ := e.write (k := "adds") (x := expr "G7.增加")
      (by rw [node]; decide +kernel)
    obtain ⟨_,used,paid⟩ := e.write (k := "removes") (x := expr "G7.扣除")
      (by rw [node]; decide +kernel)
    rw [plus] at installed
    rw [minus] at paid
    cases installed
    cases paid
    rw [unit_call (body := gains) ⟨_,_,rfl,rfl,rfl⟩,node] at earned
    rw [unit_call (body := deductions) ⟨_,_,rfl,rfl,rfl⟩,node] at used
    change eval costsLib (atPoint p 202) unitEnv deductions = _ at used
    rw [same_debits] at used
    exact authorized_gains roster link view read good use legal earned used

end Rule.Ledger.Friend
