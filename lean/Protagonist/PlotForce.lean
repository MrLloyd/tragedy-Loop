import Protagonist.PlotBalance

/-! 五强制的每一联合因子均不能导致版图密增长。逐项回到原始选择及其组，
    不要求只有单个强制效果，也不要求转移必成功。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

def NoArea (z : String) (x : V) :=
  ∃ head tags plus tail, x = .pair head (.pair tags (.pair plus tail)) ∧ ¬ Adds z plus
def NonBoard (z : String) (xs : V) := ∀ x, Has x xs → NoArea z x
def Grouped (z : String) (xs : V) := ∀ x, Has x xs → NonBoard z x

theorem nonBoard_item {z lib s env x hd tags plus rest}
    (run : eval lib s env (E.pair hd (.pair tags (.pair plus rest))) = .ok x)
    (exclude : ∀ p, eval lib s env plus = .ok p → ¬ Adds z p) :
    NoArea z x := by
  obtain ⟨_,_,_,pair,rfl⟩ := Agree.pair_run run
  obtain ⟨_,_,_,data,rfl⟩ := Agree.pair_run pair
  obtain ⟨_,_,a,_,rfl⟩ := Agree.pair_run data
  exact ⟨_,_,_,_,rfl,exclude _ a⟩

theorem nonBoard_empty {z lib s env x hd tags rest}
    (run : eval lib s env (E.pair hd (.pair tags (.pair Stock.noCounts rest))) = .ok x) :
    NoArea z x :=
  nonBoard_item run (fun _ e add => void e add.choose_spec)

theorem nonBoard_card {z lib s env x hd tags who kind n rest}
    (ok : z ∈ boardNames)
    (run : eval lib s env (E.pair hd (.pair tags
      (.pair (Stock.value (fromCard who) kind n) rest))) = .ok x) :
    NoArea z x :=
  nonBoard_item run (fun _ e add => not_card ok (adds_at add e))

theorem nonBoard_group {z lib s env test items out}
    (run : eval lib s env (group test items) = .ok out)
    (issued : ∀ x, eval lib s env items = .ok x → NonBoard z x) : Grouped z out := by
  intro choices mem y found
  rcases Event.Bound.cond_result run with yes|no
  · have e := Agree.one_run yes mem
    rw [Rule.Joint.optionalEmpty,eval.eq_7] at e
    obtain ⟨q,valid,body⟩ := ok_bind e
    rcases Event.Bound.cond_result body with empty|some
    · exact nonBoard_empty (Agree.one_run empty found)
    · rw [v,eval.eq_2] at some
      cases some
      exact issued _ valid y found
  · exact False.elim (void no mem)

theorem nonBoard_groups {z lib s env src gs out}
    (run : eval lib s env (Rule.Ledger.Power.insert src gs) = .ok out)
    (each : ∀ x u choices,
      eval lib s (("五源",x)::("先前组",u)::env) gs = .ok choices → Grouped z choices) :
    Grouped z out := by
  rw [Rule.Ledger.Power.insert,eval.eq_8] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine Agree.accumulates (Grouped z) ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,m⟩
    cases eq;contradiction
  intro u x a _ oldChoices body
  apply cat (P:=NonBoard z) body
  · exact each x u
  · intro val ev
    rw [v,eval.eq_2] at ev
    cases ev
    exact oldChoices

theorem nonBoard_factors {z lib s env out} (ok : z ∈ boardNames)
    (run : eval lib s env fifthFactors = .ok out) : Grouped z out := by
  unfold fifthFactors at run
  apply cat (P:=NonBoard z) run
  · intro result h
    apply nonBoard_groups h
    intro a u q e
    apply nonBoard_group e
    intro y rows x m
    rw [collect] at rows
    obtain ⟨_,_,_,_,_,_,body,seen⟩ := flat_member rows m
    exact nonBoard_card ok (Agree.one_run body seen)
  · intro result h
    apply nonBoard_groups h
    intro a u q e
    apply cat (P:=NonBoard z) e
    · intro w step
      apply nonBoard_group step
      intro y rows x m
      obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
      rw [collect] at col
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
      exact nonBoard_card ok (Agree.one_run one seen)
    intro y body
    apply cat (P:=NonBoard z) body
    · intro t h
      apply nonBoard_group h
      intro w rows x m
      obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
      rw [collect] at col
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
      exact nonBoard_empty (Agree.one_run one seen)
    · intro t h
      apply nonBoard_group h
      intro w rows x m
      rw [collect] at rows
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member rows m
      exact nonBoard_empty (Agree.one_run one seen)

theorem nonBoard_choice {z s env us asking} (ok : z ∈ boardNames)
    (run : eval program.library s env (Agree.forcedChoice asking) = .ok us) :
    NonBoard z us := by
  rcases Agree.chosen run with empty|⟨_,table,found⟩
  · rw [empty]
    rintro _ ⟨_,_,_,eq,mem⟩
    cases eq;contradiction
  rw [Agree.force_table,Agree.forceBody] at table
  obtain ⟨_,_,product,mem,_⟩ := Agree.kept table found
  exact Rule.Source.product_tagged (P:=NoArea z) (path:=[])
    (fun _ e => nonBoard_factors ok e) product _ mem

theorem nonBoard_credit {z lib s env plus us}
    (rows : NonBoard z us) (read : s.now.lookup "jointChoice" = some us)
    (issue : eval lib s env forcedAdd = .ok plus) : ¬ Adds z plus := by
  rintro ⟨n,m⟩
  rw [forcedAdd,forcedCredits,eval.eq_7] at issue
  obtain ⟨_,_,one⟩ := ok_bind issue
  obtain ⟨_,x,_,_,src,seen,col,found⟩ := flat_member one m
  rw [field_now read] at src
  cases src
  obtain ⟨head,tags,plus,tail,rfl,no⟩ := rows x seen
  rcases Event.Bound.cond_result col with credit | skip
  · simp only [jointData,E.first,E.second,eval.eq_4,v,eval.eq_2] at credit
    cases credit
    exact no ⟨n,found⟩
  · exact void skip found

theorem nonBoard_forced {s t l n env g out z plus}
    (full : Complete program.schema (snapshot s)) (ok : z ∈ boardNames)
    (e : Transit s t l n env g out) (dest : t.pc = pcAt "五提交")
    (write : t.now.lookup "adds" = some plus) : ¬ Adds z plus := by
  have path := List.all_eq_true.mp (List.all_eq_true.mp traced _ e.mem) (g,out) e.entry
  rw [e.jump dest] at path
  change ((Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice false) ||
       Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice true)) &&
      Agree.containsWrite n.node.effect.patch "adds" forcedAdd &&
      Agree.containsWrite n.node.effect.patch "removes" forcedTake &&
      Event.Evidence.frame n.node "tokens" && Rule.Source.prior n.node "tokens") = true at path
  simp only [Bool.and_eq_true,Bool.or_eq_true] at path
  obtain ⟨⟨⟨⟨choice,add⟩,_⟩,_⟩,_⟩ := path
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
  exact nonBoard_credit (nonBoard_choice ok select) read run

theorem Rises.before {s t l n env g out z}
    (h : Rises s t z) (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) (prior : Rule.Source.prior n.node "adds" = true) :
    ∃ plus, s.now.lookup "adds" = some plus ∧ Adds z plus := by
  obtain ⟨_,_,_,_,plus,layer,raw,atSite⟩ := h.at_write e full
  exact ⟨plus,(layer.priorField _ prior).symm.trans raw,atSite⟩

theorem Rises.not_forced {c first s t l z}
    (h : Rises s t z) (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (edge : step program s l = .ok t) (ok : z ∈ boardNames) : s.pc ≠ pcAt "五提交" := by
  intro pc
  obtain ⟨n,_,_,_,e⟩ := transit verified init reach edge
  have stable : program.nodes.all (fun n =>
      n.key != "五提交" || Rule.Source.prior n "adds") = true := by decide +kernel
  have pre := List.all_eq_true.mp stable _ e.mem
  simp only [same_pc (e.pc.symm.trans pc),bne_self_eq_false,Bool.false_or] at pre
  obtain ⟨_,rd,plus⟩ := h.before e (Invariant.reachable_layout init reach).1 pre
  cases reach with
  | initial =>
    exact (by decide : "五提交" ≠ "首队长") (same_pc (pc.symm.trans (Finale.initial_control init).2))
  | @extend u s _ prev entered =>
    obtain ⟨_,_,_,_,incoming⟩ := transit verified init prev entered
    exact nonBoard_forced (Invariant.reachable_layout init prev).1 ok incoming pc rd plus

end Joint.Plot
