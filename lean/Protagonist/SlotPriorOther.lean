import Protagonist.SlotPriorDirect

/-! 反查同一扣列的全部其余第五阶段写点。友好按控制实际允许的医生或上位存在，
    魔术师死时只扣角色格，完成触发不递交扣列。 -/
namespace Joint.SlotPrior
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round
  Joint.Plot
set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

open Rule.Friendly

theorem gift_cost {lib snap env s z minus} (safe : SafeGift s)
    (same : snap.now.lookup "activeUse" = s.now.lookup "activeUse")
    (ok : z ∈ boardNames) (issue : eval lib snap env deductions = .ok minus) : ¬ Adds z minus := by
  intro add
  unfold deductions firstOf at issue
  simp only [List.foldr] at issue
  rcases or_cond issue with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨shrine,_⟩ | ⟨_,next⟩
  · exact not_explicit safe same (by decide) shrine
  rcases or_cond next with ⟨god,_⟩ | ⟨_,next⟩
  · exact not_explicit safe same (by decide) god
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨scholar,_⟩ | ⟨_,empty⟩
  · exact not_explicit safe same (by decide) scholar
  · exact void empty add.choose_spec

theorem death_cost {snap env z minus} (ok : z ∈ boardNames)
    (issue : eval program.library snap env (expr "MZ.I13/死时") = .ok minus) : ¬ Adds z minus := by
  rintro ⟨_,mem⟩
  rw [unit_call (body:=Dusk.triggerRemoves) ⟨_,_,rfl,rfl,rfl⟩] at issue
  obtain ⟨_,_,_,_,_,_,body,seen⟩ := flat_member issue mem
  obtain ⟨_,_,pair,_,eq⟩ := Agree.pair_run (Agree.one_run body seen)
  cases eq
  obtain ⟨_,_,place,_,eq⟩ := Agree.pair_run pair
  cases eq
  exact not_card ok place

def otherBills := friendBills ++ priestPosts

def priorWrite (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => !otherBills.contains k ||
      (Agree.containsWrite n.effect.patch "removes" Stock.noCounts ||
       Agree.containsWrite n.effect.patch "removes" (expr "MZ.I13/死时") ||
       (n.key == "友好发动" && stableField n "phase" &&
         Agree.containsWrite n.effect.patch "removes" (expr "G7.扣除")))
  | _ => true

def sites (n : Node) :=
  (!(Rule.Ledger.settlement n && inFive.contains n.key) ||
    Agree.containsWrite n.effect.pre "removes" (expr "MZ.I13/死时") ||
    (Rule.Source.prior n "removes" &&
      (n.key == "五提交" || n.key == "任意提交" || otherBills.contains n.key))) &&
  n.effect.exits.all fun p => priorWrite n (target p.2)

theorem covered : program.nodes.all sites = true := by decide +kernel

theorem other_cost {c first t z minus k} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first t) (fs : FSCore t.now) (phase : fifthPhase t) (ok : z ∈ boardNames)
    (dest : t.pc = pcAt k) (key : k ∈ otherBills)
    (write : t.now.lookup "removes" = some minus) : ¬ Adds z minus := by
  cases reach with
  | initial =>
    have eq := same_pc (dest.symm.trans (Finale.initial_control init).2)
    exact False.elim ((by decide : "首队长" ∉ otherBills) (eq ▸ key))
  | @extend s t l prev edge =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev edge
    have path := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp covered _ e.mem)).2 (g,out) e.entry
    rw [e.jump dest] at path
    simp only [priorWrite,List.contains_iff_mem.mpr key,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq] at path
    rcases path with (done|dead)|⟨⟨origin,kept⟩,gift⟩
    · obtain ⟨_,_,_,_,r,look⟩ := Rule.Source.committed (Invariant.reachable_layout init prev).1
        e.mem e.run e.bound done
      rw [write] at look
      cases look
      exact fun h => void r h.choose_spec
    · obtain ⟨_,_,_,_,r,look⟩ := Rule.Source.committed (Invariant.reachable_layout init prev).1
        e.mem e.run e.bound dead
      rw [write] at look
      cases look
      exact death_cost ok r
    · obtain ⟨_,run,look⟩ := e.write (show singleWrite n.node "removes" (expr "G7.扣除") = true by
        have all : program.nodes.all (fun n =>
          !Agree.containsWrite n.effect.patch "removes" (expr "G7.扣除") ||
            singleWrite n "removes" (expr "G7.扣除")) = true := by decide +kernel
        simpa only [gift,Bool.not_true,Bool.false_or] using List.all_eq_true.mp all _ e.mem)
      rw [write] at look
      cases look
      rw [unit_call (body:=deductions) ⟨_,_,rfl,rfl,rfl⟩] at run
      have stage := fifth_stage verified init prev (fs.before edge)
        ((e.unchanged kept).symm.trans phase) (e.pc.trans (congrArg pcAt origin))
      have same : (view n.node.point s).now.lookup "activeUse" = s.now.lookup "activeUse" := by
        rw [any_view e.mem]
        exact window (t:=.opt useT) (by decide +kernel)
      exact gift_cost (stage.2 (by decide)) same ok run

theorem no_cost {c first s t l n env g out z mid ids prep minus} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (e : Transit s t l n env g out)
    (fs : FSCore s.now) (phase : fifthPhase s) (ok : z ∈ boardNames)
    (sale : Rule.Ledger.settlement n.node = true)
    (layer : Rule.Source.Layer s t n.node (env ++ n.env) mid ids prep)
    (read : mid.now.lookup "removes" = some minus) : ¬ Adds z minus := by
  have five := (fifth_stage verified init reach fs phase e.pc).1
  have shape := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp covered _ e.mem)).1
  simp only [sale,List.contains_iff_mem.mpr five,Bool.true_and,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at shape
  rcases shape with dead|⟨prior,key⟩
  · obtain ⟨_,value,inside⟩ := written_eval layer.first (Agree.containsWrite_mem dead)
    have col := install_present layer.installed inside
    rw [read] at col
    cases col
    exact death_cost ok value
  have write := (layer.priorField _ prior).symm.trans read
  rcases key with (forced|direct)|other
  · have target := e.pc.trans (congrArg pcAt forced)
    cases reach with
    | initial =>
      exact False.elim ((by decide : "五提交" ≠ "首队长")
        (same_pc (target.symm.trans (Finale.initial_control init).2)))
    | @extend u s _ prev entered =>
      obtain ⟨_,_,_,_,incoming⟩ := transit verified init prev entered
      exact debit_forced (Invariant.reachable_layout init prev).1 ok incoming target write
  · exact direct_cost verified init reach (e.pc.trans (congrArg pcAt direct)) phase ok write
  · exact other_cost verified init reach fs phase ok e.pc other write

end Joint.SlotPrior
