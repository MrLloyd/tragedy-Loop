import Protagonist.SlotPriorReport

/-! 第五阶段强制积的扣列独立于增加列。逐项核实转移扣在卡格，移动无扣，
    心理医生扣不安，鬼魂和强制空项均无扣。 -/
namespace Joint.SlotPrior
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round
  Joint.Plot
set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

def NoDebit (z : String) (x : V) :=
  ∃ head tags plus minus tail, x = .pair head (.pair tags (.pair plus (.pair minus tail))) ∧ ¬ Adds z minus
def NoDebits (z : String) (xs : V) := ∀ x, Has x xs → NoDebit z x
def SafeChoices (z : String) (xs : V) := ∀ x, Has x xs → NoDebits z x

theorem debit_item {z lib s env x hd tags plus minus rest}
    (run : eval lib s env (E.pair hd (.pair tags (.pair plus (.pair minus rest)))) = .ok x)
    (exclude : ∀ p, eval lib s env minus = .ok p → ¬ Adds z p) :
    NoDebit z x := by
  obtain ⟨_,_,_,pair,rfl⟩ := Agree.pair_run run
  obtain ⟨_,_,_,data,rfl⟩ := Agree.pair_run pair
  obtain ⟨_,_,_,debits,rfl⟩ := Agree.pair_run data
  obtain ⟨_,_,a,_,rfl⟩ := Agree.pair_run debits
  exact ⟨_,_,_,_,_,rfl,exclude _ a⟩

theorem debit_empty {z lib s env x hd tags plus rest}
    (run : eval lib s env (E.pair hd (.pair tags (.pair plus (.pair Stock.noCounts rest)))) = .ok x) :
    NoDebit z x :=
  debit_item run (fun _ e add => void e add.choose_spec)

theorem debit_card {z lib s env x hd tags who plus kind n rest}
    (ok : z ∈ boardNames)
    (run : eval lib s env (E.pair hd (.pair tags
      (.pair plus (.pair (Stock.value (fromCard who) kind n) rest)))) = .ok x) :
    NoDebit z x :=
  debit_item run (fun _ e add => not_card ok (adds_at add e))

theorem debit_group {z lib s env test items out}
    (run : eval lib s env (group test items) = .ok out)
    (issued : ∀ x, eval lib s env items = .ok x → NoDebits z x) : SafeChoices z out := by
  intro choices mem y found
  rcases Event.Bound.cond_result run with yes|no
  · have e := Agree.one_run yes mem
    rw [Rule.Joint.optionalEmpty,eval.eq_7] at e
    obtain ⟨q,valid,body⟩ := ok_bind e
    rcases Event.Bound.cond_result body with empty|some
    · exact debit_empty (Agree.one_run empty found)
    · rw [v,eval.eq_2] at some
      cases some
      exact issued _ valid y found
  · exact False.elim (void no mem)

theorem debit_groups {z lib s env src gs out}
    (run : eval lib s env (Rule.Ledger.Power.insert src gs) = .ok out)
    (each : ∀ x u choices,
      eval lib s (("五源",x)::("先前组",u)::env) gs = .ok choices → SafeChoices z choices) :
    SafeChoices z out := by
  rw [Rule.Ledger.Power.insert,eval.eq_8] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine Agree.accumulates (SafeChoices z) ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,m⟩
    cases eq;contradiction
  intro u x a _ oldChoices body
  apply cat (P:=NoDebits z) body
  · exact each x u
  · intro val ev
    rw [v,eval.eq_2] at ev
    cases ev
    exact oldChoices

theorem debit_factors {z lib s env out} (ok : z ∈ boardNames)
    (run : eval lib s env fifthFactors = .ok out) : SafeChoices z out := by
  unfold fifthFactors at run
  apply cat (P:=NoDebits z) run
  · intro result h
    apply debit_groups h
    intro a u q e
    apply debit_group e
    intro y rows x m
    rw [collect] at rows
    obtain ⟨_,_,_,_,_,_,body,seen⟩ := flat_member rows m
    exact debit_empty (Agree.one_run body seen)
  · intro result h
    apply debit_groups h
    intro a u q e
    apply cat (P:=NoDebits z) e
    · intro w step
      apply debit_group step
      intro y rows x m
      obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
      rw [collect] at col
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
      exact debit_card ok (Agree.one_run one seen)
    intro y body
    apply cat (P:=NoDebits z) body
    · intro t h
      apply debit_group h
      intro w rows x m
      obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
      rw [collect] at col
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
      exact debit_empty (Agree.one_run one seen)
    · intro t h
      apply debit_group h
      intro w rows x m
      rw [collect] at rows
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member rows m
      exact debit_card ok (Agree.one_run one seen)

theorem debit_choice {z s env us asking} (ok : z ∈ boardNames)
    (run : eval program.library s env (Agree.forcedChoice asking) = .ok us) :
    NoDebits z us := by
  rcases Agree.chosen run with empty|⟨_,table,found⟩
  · rw [empty]
    rintro _ ⟨_,_,_,eq,mem⟩
    cases eq;contradiction
  rw [Agree.force_table,Agree.forceBody] at table
  obtain ⟨_,_,product,mem,_⟩ := Agree.kept table found
  exact Rule.Source.product_tagged (P:=NoDebit z) (path:=[])
    (fun _ e => debit_factors ok e) product _ mem

theorem debit_output {z lib s env minus us}
    (rows : NoDebits z us) (read : s.now.lookup "jointChoice" = some us)
    (issue : eval lib s env forcedTake = .ok minus) : ¬ Adds z minus := by
  rintro ⟨n,m⟩
  rw [forcedTake,Rule.Ledger.debitExpr] at issue
  obtain ⟨_,x,_,_,src,seen,col,found⟩ := flat_member issue m
  rw [field_now read] at src
  cases src
  obtain ⟨head,tags,plus,debits,tail,rfl,no⟩ := rows x seen
  simp only [jointData,E.first,E.second,eval.eq_4,v,eval.eq_2] at col
  cases col
  exact no ⟨n,found⟩

theorem debit_forced {s t l n env g out z plus}
    (full : Complete program.schema (snapshot s)) (ok : z ∈ boardNames)
    (e : Transit s t l n env g out) (dest : t.pc = pcAt "五提交")
    (write : t.now.lookup "removes" = some plus) : ¬ Adds z plus := by
  have path := List.all_eq_true.mp (List.all_eq_true.mp traced _ e.mem) (g,out) e.entry
  rw [e.jump dest] at path
  change ((Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice false) ||
       Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice true)) &&
      Agree.containsWrite n.node.effect.patch "adds" forcedAdd &&
      Agree.containsWrite n.node.effect.patch "removes" forcedTake &&
      Event.Evidence.frame n.node "tokens" && Rule.Source.prior n.node "tokens") = true at path
  simp only [Bool.and_eq_true,Bool.or_eq_true] at path
  obtain ⟨⟨⟨⟨choice,_⟩,add⟩,_⟩,_⟩ := path
  have preItem : ∃ asking, ("jointChoice",Agree.forcedChoice asking) ∈ n.node.effect.pre := by
    rcases choice with h|h
    · exact ⟨false,Agree.containsWrite_mem h⟩
    · exact ⟨true,Agree.containsWrite_mem h⟩
  obtain ⟨ask,mem⟩ := preItem
  obtain ⟨mid,ids,prep,d⟩ := Rule.Source.layer full e.mem e.run e.bound (Agree.containsWrite_mem add)
  obtain ⟨_,run,look⟩ := d.after _ _ (Agree.containsWrite_mem add)
  rw [write] at look
  cases look
  obtain ⟨x,select,member⟩ := written_eval d.first mem
  have access : grant program.schema 310 .now "jointChoice" = some (Rule.Joint.row jointT) := by decide +kernel
  have read : (Rule.Source.view mid).now.lookup "jointChoice" = some x :=
    (visible_lookup access _).trans (install_present d.installed member)
  exact debit_output (debit_choice ok select) read run

end Joint.SlotPrior
