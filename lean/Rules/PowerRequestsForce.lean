import Rules.PowerRequestsTransfer

/-! 第五阶段同时强制。逐个因子核对申请，再沿相容性筛选和联合选择回到原申请。 -/
namespace Rule.Ledger.Power
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def group (flag items : E) := Joint.group jointT flag (Joint.optionalEmpty items
  (Joint.sure (args0.pair (effect (adds:=Stock.noCounts)))))

theorem checked_group {lib s env test items r old out}
    (run : eval lib s env (group test items) = .ok out)
    (issued : ∀ x, eval lib s env items = .ok x → Entries r old x) :
    Factors r old out := by
  intro choices mem y found
  rcases Event.Bound.cond_result run with yes|no
  · have e := Agree.one_run yes mem
    rw [Joint.optionalEmpty,eval.eq_7] at e
    obtain ⟨q,valid,body⟩ := ok_bind e
    rcases Event.Bound.cond_result body with empty|some
    · exact blank (Agree.one_run empty found)
    · rw [v,eval.eq_2] at some
      cases some
      exact issued _ valid y found
  · exact False.elim (void no mem)

def insert (src gs : E) := E.fold "五源" "先前组" src (.empty .seq (Joint.row jointT))
  (gs.cat (v "先前组"))

theorem groups {lib s env src gs out old} (link : LiveLink lib) (ready : Scope s.now)
    (source : sourceMark src = .member)
    (run : eval lib s env (insert src gs) = .ok out)
    (each : ∀ x ∈ Invariant.entities s.now, ∀ u choices,
      eval lib s (("五源",x)::("先前组",u)::env) gs = .ok choices → Factors s.now old choices) :
    Factors s.now old out := by
  rw [insert,eval.eq_8] at run
  obtain ⟨_,entry,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine Agree.accumulates (Factors s.now old) ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,m⟩
    cases eq;contradiction
  intro u x a present oldChoices body
  have valid := source_ok link ready entry (x:=x) ⟨_,_,_,rfl,present⟩
  rw [source] at valid
  apply cat (P:=Entries s.now old) body
  · exact each x valid u
  · intro val ev
    rw [v,eval.eq_2] at ev
    cases ev
    exact oldChoices

def shiftTree :=
  let a := v "五源"
  let t := v "五目标"
  let k := v "五种"
  flat "五目标" (Stock.other a) (Joint.part jointT)
    (collect "五种" (carried a) (Joint.part jointT)
      (Joint.choice (seat "J") (fields [text t,text k])
        ((fields [Dusk.label a (current a) "转移"]).pair (transfer (fromCard a) (fromCard t) k))))

theorem tree {lib s env a u old out} (link : LiveLink lib) (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old)) (member : a ∈ Invariant.entities s.now)
    (run : eval lib s (("五源",a)::("先前组",u)::env) shiftTree = .ok out) :
    Entries s.now old out := by
  intro x m
  unfold shiftTree at run
  obtain ⟨_,t,_,_,src,hit,body,found⟩ := flat_member run m
  have actual : t ∈ Invariant.entities s.now := source_ok link ready src hit
  obtain ⟨z,hz,rfl⟩ := ready.crew.listed _ member
  obtain ⟨p,hp,rfl⟩ := ready.crew.listed _ actual
  rw [collect] at body
  obtain ⟨_,_,_,_,kinds,selected,piece,item⟩ := flat_member body found
  obtain ⟨k,kind,rfl,count⟩ := carried_kind (a:=z) (by decide)
    (fun _ _ => card_value (by decide) (by rw [v,eval.eq_2];rfl) hz) look kinds selected
  apply entry (Agree.one_run piece item)
  intro data e
  exact shift actual kind count (card_value (by decide) (by rw [v,eval.eq_2];rfl) hz)
    (card_value (by decide) (by rw [v,eval.eq_2];rfl) hp) (by rw [v,eval.eq_2];rfl) e

theorem factors {lib s env old out} (link : LiveLink lib) (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old)) (run : eval lib s env fifthFactors = .ok out) :
    Factors s.now old out := by
  unfold fifthFactors at run
  apply cat (P:=Entries s.now old) run
  · intro result h
    apply groups link ready (by decide) h
    intro a _ u q e
    apply checked_group e
    intro y rows x m
    rw [collect] at rows
    obtain ⟨_,t,_,_,src,hit,body,seen⟩ := flat_member rows m
    have actual : t ∈ Invariant.entities s.now := source_ok link ready src hit
    apply plain_item (Agree.one_run body seen)
    intro credit issued
    exact added ready actual (k:="不安") (n:=1) (x:=v "五目标") (by decide) (by decide)
      (by rw [v,eval.eq_2];rfl) issued
  · intro result h
    apply groups link ready (by decide) h
    intro a member u q e
    apply cat (P:=Entries s.now old) e
    · intro v step
      apply checked_group step
      exact fun _ rows => tree link ready look member rows
    intro y body
    apply cat (P:=Entries s.now old) body
    · intro t h
      apply checked_group h
      intro w rows x m
      obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
      rw [collect] at col
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
      exact blank (Agree.one_run one seen)
    · intro t h
      apply checked_group h
      intro w rows x m
      rw [collect] at rows
      obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member rows m
      exact blank (Agree.one_run one seen)

theorem joint {s env old us asking} (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old))
    (run : eval program.library s env (Agree.forcedChoice asking) = .ok (packedSlips us)) :
    ∀ u ∈ us, Issue s.now old (cells u.credit) (cells u.debit) := by
  intro u m
  have issued : Entries s.now old (packedSlips us) := by
    rcases Agree.chosen run with empty|⟨_,table,found⟩
    · rw [empty]
      rintro _ ⟨_,_,_,eq,mem⟩;cases eq;contradiction
    rw [Agree.force_table,Agree.forceBody] at table
    obtain ⟨_,_,product,mem,_⟩ := Agree.kept table found
    have link : LiveLink Agree.forceLib := ⟨_,_,rfl,rfl,rfl⟩
    exact Source.product_tagged (P:=Item s.now old) (path:=[])
      (fun _ e => factors link ready look e) product _ mem
  have part := issued u.encode ⟨_,_,_,rfl,List.mem_map_of_mem m⟩
  exact part _ _ _ rfl _ _ _ rfl

end Rule.Ledger.Power
