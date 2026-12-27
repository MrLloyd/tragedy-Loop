import Rules.PowerRequests
import Rules.Position
import Rules.Reachability
import Rules.ReachableInvariant
import Finite.StockTransferLaw

/-! G3/47.8–9。嵌入真实因子积，证明五强制中同时有转入、转出的分量至多一个。
    计数按实际列的重数，不能把重复的两条转移去重。 -/
namespace Rule.TransferReview
open Machine Casting Deal Deal.Evidence Ledger Ledger.Power Progress Space.Safety Space.Cost Round
set_option maxRecDepth 22000
set_option maxHeartbeats 1900000

def paid : V → Bool
  | .pair _ (.pair _ (.pair plus (.pair minus _))) => plus != cells [] && minus != cells []
  | _ => false

def possible : V → Bool
  | .many _ _ options => options.any paid
  | _ => false

def Bound (n : Nat) (out : V) := ∃ t ys, out = .many .seq t ys ∧ ys.countP possible ≤ n
def Rows (n : Nat) (out : V) := ∀ row, Has row out →
  ∃ t ys, row = .many .seq t ys ∧ ys.countP paid ≤ n

theorem accumulate {xs : List V} {a z : V} {f : V → V → Result V} {n : Nat}
    (P : Nat → V → Prop) (p : V → Bool) (start : P n a) (done : xs.foldlM f a = .ok z)
    (next : ∀ u x v i, x ∈ xs → P i u → f u x = .ok v → P (i + if p x then 1 else 0) v) :
    P (n + xs.countP p) z := by
  induction xs generalizing a n with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨b,made,rest⟩ := ok_bind done
    have h := ih (next a x b n (by simp) start made) rest
      (fun u y v i hy => next u y v i (List.mem_cons_of_mem _ hy))
    rwa [List.countP_cons, Nat.add_comm (xs.countP p), ← Nat.add_assoc]

theorem combine {lib s env x y out i j}
    (run : eval lib s env (x.cat y) = .ok out)
    (left : ∀ u, eval lib s env x = .ok u → Bound i u)
    (right : ∀ u, eval lib s env y = .ok u → Bound j u) :
    Bound (i+j) out := by
  rw [E.cat,eval.eq_5] at run
  obtain ⟨a,ha,h⟩ := ok_bind run
  obtain ⟨b,hb,e⟩ := ok_bind h
  obtain ⟨_,xs,rfl,hi⟩ := left a ha
  obtain ⟨_,ys,rfl,hj⟩ := right b hb
  cases e
  exact ⟨_,xs ++ ys,rfl,by rw [List.countP_append];exact Nat.add_le_add hi hj⟩

theorem product_bound {lib s env src t out}
    (run : eval lib s env (Joint.product t src) = .ok out)
    (source : ∀ y, eval lib s env src = .ok y → Bound 1 y) : Rows 1 out := by
  rw [Joint.product,eval.eq_8] at run
  obtain ⟨g,groups,rest⟩ := ok_bind run
  obtain ⟨_,fs,rfl,limit⟩ := source g groups
  simp only [E.one,eval.eq_4,E.empty,eval.eq_1,Bind.bind,Except.bind,Unary.apply,Pure.pure,
    Except.pure] at rest
  suffices h : Rows (0 + fs.countP possible) out by
    intro row mem
    obtain ⟨_,_,rfl,b⟩ := h row mem
    exact ⟨_,_,rfl,by omega⟩
  refine accumulate Rows possible ?_ rest ?_
  · rintro row ⟨_,_,_,eq,m⟩
    cases eq
    cases List.mem_singleton.mp m
    exact ⟨_,[],rfl,by simp⟩
  intro a factor b i _ prev step row found
  obtain ⟨_,_,_,src,rfl,_,back⟩ := flat_trace step
  obtain ⟨_,_,_,eq,m⟩ := found
  cases eq
  simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at src
  cases src
  obtain ⟨old,prior,_,⟨_,_,_,q⟩,here⟩ := back _ m
  obtain ⟨_,_,_,inside,eq,find⟩ := Event.Routes.each_collected q
  cases eq
  simp [v,eval.eq_2,List.lookup_cons,need] at inside
  cases inside
  obtain ⟨part,hm,_,e⟩ := find row here
  obtain ⟨_,xs,rfl,ih⟩ := prev old ⟨_,_,_,rfl,prior⟩
  simp only [v,E.cat,E.one,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,
    need,Bind.bind,Except.bind,Binary.apply,Unary.apply,arrange,beq_self_eq_true] at e
  cases e
  refine ⟨_,xs ++ [part],rfl,?_⟩
  rw [List.countP_append,List.countP_cons,List.countP_nil,Nat.zero_add]
  apply Nat.add_le_add ih
  by_cases h : paid part = true
  · rw [if_pos h,possible,if_pos (List.any_eq_true.mpr ⟨part,hm,h⟩)]
    exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.zero_le _

theorem insert_bound {lib s env src gs out n} (p : V → Bool)
    (run : eval lib s env (Power.insert src gs) = .ok out)
    (limit : ∀ t xs, eval lib s env src = .ok (.many .seq t xs) → xs.countP p ≤ n)
    (person : ∀ x acc ys, eval lib s (("五源",x)::("先前组",acc)::env) gs = .ok ys →
      Bound (if p x then 1 else 0) ys) : Bound n out := by
  rw [Power.insert,eval.eq_8] at run
  obtain ⟨_,source,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rename_i _ _ xs
  have h := limit _ _ source
  rw [E.empty,eval.eq_1] at rest
  have all : Bound (0 + xs.countP p) out := by
    refine accumulate Bound p (n:=0) ?_ rest ?_
    · exact ⟨_,[],rfl,by simp⟩
    intro u x b i _ prev step
    rw [Nat.add_comm]
    apply combine step (person _ _)
    intro v e
    rw [Casting.v,eval.eq_2] at e
    cases e
    exact prev
  obtain ⟨_,_,rfl,q⟩ := all
  exact ⟨_,_,rfl,by omega⟩

theorem free_item {lib s env x} {head tags plus minus rest : E}
    (run : eval lib s env (head.pair (tags.pair (plus.pair (minus.pair rest)))) = .ok x)
    (ok : plus = Stock.noCounts ∨ minus = Stock.noCounts) : paid x = false := by
  obtain ⟨_,_,_,one,rfl⟩ := Agree.pair_run run
  obtain ⟨_,_,_,two,rfl⟩ := Agree.pair_run one
  obtain ⟨_,_,add,three,rfl⟩ := Agree.pair_run two
  obtain ⟨_,_,take,_,rfl⟩ := Agree.pair_run three
  rcases ok with rfl|rfl
  · rw [Stock.noCounts,E.empty,eval.eq_1] at add
    cases add
    simp [paid,cells]
  · rw [Stock.noCounts,E.empty,eval.eq_1] at take
    cases take
    simp [paid,cells]

theorem free_group {lib s env test items out}
    (run : eval lib s env (Power.group test items) = .ok out)
    (plain : ∀ x, eval lib s env items = .ok x → ∀ q, Has q x → paid q = false) : Bound 0 out := by
  rcases Event.Bound.cond_result run with yes|no
  · obtain ⟨_,body,rfl⟩ := Event.Bound.one_result yes
    refine ⟨_,_,rfl,Nat.le_of_eq (List.countP_eq_zero.mpr ?_)⟩
    intro a m
    cases List.mem_singleton.mp m
    intro some
    unfold possible at some
    split at some <;> try contradiction
    obtain ⟨q,inq,active⟩ := List.any_eq_true.mp some
    rw [Joint.optionalEmpty,eval.eq_7] at body
    obtain ⟨_,valid,step⟩ := ok_bind body
    rcases Event.Bound.cond_result step with fallback|recorded
    · have part := Agree.one_run fallback (y:=q) ⟨_,_,_,rfl,inq⟩
      exact Bool.false_ne_true ((free_item part (.inl rfl)).symm.trans active)
    · rw [v,eval.eq_2] at recorded
      cases recorded
      exact Bool.false_ne_true ((plain _ valid q ⟨_,_,_,rfl,inq⟩).symm.trans active)
  · rw [E.empty,eval.eq_1] at no
    cases no
    exact ⟨_,_,rfl,by simp⟩

def tree := V.key "卡" "御神木"
theorem one_group {lib s env a u check items out}
    (run : eval lib s (("五源",a)::("先前组",u)::env)
      (Power.group (both ((v "五源").eq (card "御神木")) check) items) = .ok out) :
    Bound (if a == tree then 1 else 0) out := by
  rcases or_cond run with ⟨test,yes⟩|⟨_,no⟩
  · have same := (checked_both test).1
    rw [E.eq,eval.eq_5,v,eval.eq_2,card,E.key,eval.eq_1] at same
    have eq : a == tree := V.b.inj (Except.ok.inj same)
    obtain ⟨_,_,rfl⟩ := Event.Bound.one_result yes
    exact ⟨_,_,rfl,by simp [eq,List.countP_cons];split <;> omega⟩
  · rw [E.empty,eval.eq_1] at no
    cases no
    exact ⟨_,_,rfl,by simp⟩

theorem tree_once {xs : List V} (u : xs.Nodup) :
    xs.countP (fun x => x == tree) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp u
    rw [List.countP_cons]
    split
    · next h =>
      have same := beq_iff_eq.mp h
      have clear : xs.countP (fun y => y == tree) = 0 :=
        List.countP_eq_zero.mpr fun y m hit =>
          fresh ((same.trans (beq_iff_eq.mp hit).symm) ▸ m)
      simp [clear]
    · exact ih rest

theorem at_most_one {lib s env out} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env fifthFactors = .ok out) : Bound 1 out := by
  unfold fifthFactors at run
  apply combine (i:=0) (j:=1) run
  · intro u e
    apply insert_bound (fun _ => false) e (by simp)
    intro x acc ys r
    apply free_group r
    intro q src y m
    rw [collect] at src
    obtain ⟨_,_,_,_,_,_,term,found⟩ := flat_member src m
    exact free_item (Agree.one_run term found) (.inr rfl)
  intro u e
  apply insert_bound (fun x => x == tree) e
  · intro t xs h
    obtain ⟨_,eq,distinct,_⟩ := living link ready h
    cases eq
    exact tree_once distinct
  intro x acc ys r
  apply combine (i:=(if x == tree then 1 else 0)) (j:=0) r (fun _ h => one_group h)
  intro z h
  apply combine (i:=0) (j:=0) h
  · intro b hit
    apply free_group hit
    intro q src y m
    obtain ⟨_,_,_,_,_,_,rows,found⟩ := flat_member src m
    rw [collect] at rows
    obtain ⟨_,_,_,_,_,_,term,item⟩ := flat_member rows found
    exact free_item (Agree.one_run term item) (.inl rfl)
  · intro b hit
    apply free_group hit
    intro q src y m
    rw [collect] at src
    obtain ⟨_,_,_,_,_,_,term,found⟩ := flat_member src m
    exact free_item (Agree.one_run term found) (.inl rfl)

theorem selected {s env us asking} (ready : Scope s.now)
    (run : eval program.library s env (Agree.forcedChoice asking) = .ok (packedSlips us)) :
    (us.map Slip.encode).countP paid ≤ 1 := by
  rcases Agree.chosen run with empty|⟨_,table,mem⟩
  · have eq := (V.many.inj empty).2.2
    rw [eq]
    simp
  · rw [Agree.force_table,Agree.forceBody] at table
    obtain ⟨_,_,product,chosen,_⟩ := Agree.kept table mem
    have link : LiveLink Agree.forceLib := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨_,_,eq,bound⟩ := product_bound product (fun _ => at_most_one link ready) _ chosen
    rw [(V.many.inj eq).2.2]
    exact bound

def Exact (x : V) := ∀ u : Slip, x = u.encode →
  Ordinary u ∨ ∃ z p k, UnitShift u (z,k) (p,k)
def ExactRows (x : V) := ∀ choices, Has choices x → ∀ item, Has item choices → Exact item

theorem single {lib s env addr k xs}
    (run : eval lib s env (Stock.value addr k (.n 1)) = .ok (cells xs)) :
    ∃ z t, xs = [((z,t),1)] ∧ eval lib s env k = .ok (.key "种类" t) := by
  obtain ⟨a,r,e⟩ := Event.Bound.one_result run
  have h : xs.map Ledger.row = [a] := (V.many.inj e).2.2
  rcases xs with _|⟨⟨⟨z,t⟩,n⟩,tail⟩
  · contradiction
  simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨_,_,pair,unit,eq⟩ := Agree.pair_run r
  obtain ⟨_,_,_,kind,rfl⟩ := Agree.pair_run pair
  rw [E.n,eval.eq_1] at unit
  cases unit
  unfold Ledger.row code at eq
  cases eq
  exact ⟨_,_,rfl,kind⟩

theorem precise {lib s env x} {head tags plus minus rest : E}
    (run : eval lib s env (head.pair (tags.pair (plus.pair (minus.pair rest)))) = .ok x)
    (ok : plus = Stock.noCounts ∨ minus = Stock.noCounts ∨
      ∃ z p k, plus = Stock.value p k (.n 1) ∧ minus = Stock.value z k (.n 1)) : Exact x := by
  obtain ⟨_,_,_,one,rfl⟩ := Agree.pair_run run
  obtain ⟨_,_,_,two,rfl⟩ := Agree.pair_run one
  obtain ⟨_,_,add,three,rfl⟩ := Agree.pair_run two
  obtain ⟨_,_,take,_,rfl⟩ := Agree.pair_run three
  intro u eq
  rw [Slip.encode] at eq
  cases eq
  rcases ok with rfl|rfl|⟨_,_,_,rfl,rfl⟩
  · rw [Stock.noCounts,E.empty,eval.eq_1] at add
    exact .inl (.inl (injective.mp (Except.ok.inj add).symm))
  · rw [Stock.noCounts,E.empty,eval.eq_1] at take
    exact .inl (.inr (injective.mp (Except.ok.inj take).symm))
  · obtain ⟨p,k,h,kind⟩ := single add
    obtain ⟨z,k',g,kind'⟩ := single take
    rw [kind] at kind'
    cases kind'
    exact .inr ⟨z,p,k,g,h⟩

theorem exact_group {lib s env test items out}
    (run : eval lib s env (Power.group test items) = .ok out)
    (issued : ∀ x, eval lib s env items = .ok x → ∀ q, Has q x → Exact q) : ExactRows out := by
  intro choices mem y found
  rcases Event.Bound.cond_result run with yes|no
  · have e := Agree.one_run yes mem
    rw [Joint.optionalEmpty,eval.eq_7] at e
    obtain ⟨q,valid,body⟩ := ok_bind e
    rcases Event.Bound.cond_result body with empty|some
    · exact precise (Agree.one_run empty found) (.inl rfl)
    · rw [v,eval.eq_2] at some
      cases some
      exact issued _ valid y found
  · exact False.elim (void no mem)

theorem exact_insert {lib s env src gs out} (run : eval lib s env (Power.insert src gs) = .ok out)
    (each : ∀ x u choices, eval lib s (("五源",x)::("先前组",u)::env) gs = .ok choices →
      ExactRows choices) : ExactRows out := by
  rw [Power.insert,eval.eq_8] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine Agree.accumulates ExactRows ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,m⟩
    cases eq;contradiction
  intro u x a _ oldChoices body choice seen
  rcases Agree.from_cat body seen with ⟨_,e,h⟩|⟨_,e,h⟩
  · exact each x u _ e _ h
  · rw [v,eval.eq_2] at e
    cases e
    exact oldChoices _ h

theorem exact_cat {lib s env a b out} (run : eval lib s env (a.cat b) = .ok out)
    (left : ∀ x, eval lib s env a = .ok x → ExactRows x)
    (right : ∀ x, eval lib s env b = .ok x → ExactRows x) : ExactRows out := by
  intro x m
  rcases Agree.from_cat run m with ⟨_,e,h⟩|⟨_,e,h⟩
  · exact left _ e _ h
  · exact right _ e _ h

theorem exact_factors {lib s env out} (run : eval lib s env fifthFactors = .ok out) :
    ExactRows out := by
  unfold fifthFactors at run
  apply exact_cat run
  · intro v r
    apply exact_insert r
    intro a u q e
    apply exact_group e
    intro y rows x m
    rw [collect] at rows
    obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member rows m
    exact precise (Agree.one_run one seen) (.inr (.inl rfl))
  intro v r
  apply exact_insert r
  intro a u q e
  apply exact_cat e
  · intro t h
    apply exact_group h
    intro w rows x m
    obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
    rw [collect] at col
    obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
    apply precise (Agree.one_run one seen)
    exact .inr (.inr ⟨_,_,_,rfl,rfl⟩)
  intro y body
  apply exact_cat body
  · intro t h
    apply exact_group h
    intro w rows x m
    obtain ⟨_,_,_,_,_,_,col,found⟩ := flat_member rows m
    rw [collect] at col
    obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member col found
    exact precise (Agree.one_run one seen) (.inl rfl)
  · intro t h
    apply exact_group h
    intro w rows x m
    rw [collect] at rows
    obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member rows m
    exact precise (Agree.one_run one seen) (.inl rfl)

theorem exact_choice {s env us asking}
    (run : eval program.library s env (Agree.forcedChoice asking) = .ok (packedSlips us)) :
    ∀ u ∈ us, Ordinary u ∨ ∃ z p k, UnitShift u (z,k) (p,k) := by
  intro u m
  have issued : ∀ x, Has x (packedSlips us) → Exact x := by
    rcases Agree.chosen run with empty|⟨_,table,found⟩
    · rw [empty]
      rintro _ ⟨_,_,_,eq,mem⟩;cases eq;contradiction
    rw [Agree.force_table,Agree.forceBody] at table
    obtain ⟨_,_,product,mem,_⟩ := Agree.kept table found
    exact Source.product_tagged (P:=Exact) (path:=[])
      (fun _ e => exact_factors e) product _ mem
  exact issued u.encode ⟨_,_,_,rfl,List.mem_map_of_mem m⟩ _ rfl

theorem retained :
    program.nodes.all (fun n => !(n.effect.patch.map Prod.fst).contains "jointChoice") = true :=
  by decide +kernel

theorem kept {s u n l env mid ids prep k}
    (exec : execute program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (d : Source.Layer s u n.node (env ++ n.env) mid ids prep)
    (post : k ∉ n.node.effect.patch.map Prod.fst) :
    u.now.lookup k = mid.now.lookup k := by
  unfold execute at exec
  rw [bound] at exec
  obtain ⟨_,e,exec⟩ := ok_bind exec
  cases e
  obtain ⟨⟨_,_⟩,patch,exec⟩ := ok_bind exec
  obtain ⟨_,_,exec⟩ := ok_bind exec
  obtain ⟨⟨_,_⟩,_,exec⟩ := ok_bind exec
  obtain ⟨_,_,exec⟩ := ok_bind exec
  obtain ⟨_,_,exec⟩ := ok_bind exec
  obtain ⟨_,_,exec⟩ := ok_bind exec
  cases exec
  unfold executePatch at patch
  obtain ⟨_,pre,r⟩ := ok_bind patch
  cases Except.ok.inj (pre.symm.trans d.first)
  obtain ⟨_,installed,r⟩ := ok_bind r
  cases Except.ok.inj (installed.symm.trans d.installed)
  obtain ⟨_,_,r⟩ := ok_bind r
  obtain ⟨_,writes,r⟩ := ok_bind r
  obtain ⟨_,committed,r⟩ := ok_bind r
  cases r
  have same := writes_names (p:=program) (n:=n.node) (env:=env ++ n.env) writes
  exact (install_frame committed).2.2 k (.inl (by rw [same]; exact post))

def movesBoth (u : Slip) := !u.credit.isEmpty && !u.debit.isEmpty

theorem recorded {c t} (reach : GameReach c t) (pc : t.pc = pcAt "五提交") :
    ∃ us old, t.now.lookup "jointChoice" = some (packedSlips us) ∧
      t.now.lookup "tokens" = some (cells old) ∧
      t.now.lookup "removes" = some (cells (debits us)) ∧
      t.now.lookup "adds" = some (cells (credits old us)) ∧
      (us.filter movesBoth).length ≤ 1 ∧
      ∀ u ∈ us, Ordinary u ∨ ∃ z p k, UnitShift u (z,k) (p,k) := by
  obtain ⟨first,init,path⟩ := reach
  have access : grant program.schema 310 .now "jointChoice" = some (Joint.row jointT) := by decide +kernel
  obtain ⟨_,look,typed⟩ := state_read (Invariant.reachable_layout init path).1 access
  obtain ⟨us,rfl⟩ := decode_slips typed
  obtain ⟨_,tokens,counts⟩ := state_read (Invariant.reachable_layout init path).1 tokenAccess.1
  obtain ⟨old,rfl⟩ := decoded counts
  refine ⟨us,old,look,tokens,?_⟩
  cases path with
  | initial =>
    rw [(Finale.initial_control init).2] at pc
    exact False.elim ((by decide : "首队长" ≠ "五提交") (same_pc pc))
  | @extend s t l prev edge =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have info := List.all_eq_true.mp (List.all_eq_true.mp Power.traced n.node e.mem) (g,out) e.entry
    change Power.edges n.node g (target out) = true at info
    rw [e.jump pc] at info
    change ((Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice false) ||
       Agree.containsWrite n.node.effect.pre "jointChoice" (Agree.forcedChoice true)) &&
      Agree.containsWrite n.node.effect.patch "adds" forcedAdd &&
      Agree.containsWrite n.node.effect.patch "removes" forcedTake &&
      Event.Evidence.frame n.node "tokens" && Source.prior n.node "tokens") = true at info
    simp only [Bool.and_eq_true,Bool.or_eq_true] at info
    obtain ⟨⟨⟨⟨choice,plus⟩,minus⟩,unchanged⟩,prior⟩ := info
    have preItem : ∃ ask, ("jointChoice",Agree.forcedChoice ask) ∈ n.node.effect.pre := by
      rcases choice with first|second
      · exact ⟨false,Agree.containsWrite_mem first⟩
      · exact ⟨true,Agree.containsWrite_mem second⟩
    obtain ⟨ask,slot⟩ := preItem
    have noAfter := List.all_eq_true.mp retained n.node e.mem
    obtain ⟨_,_,run,stored⟩ := Event.Evidence.pre_lookup e.run slot (by simpa using noAfter)
    rw [look] at stored
    cases stored
    rw [Source.actual_view e.mem] at run
    have full := (Invariant.reachable_layout init prev).1
    obtain ⟨mid,ids,prep,d⟩ := Source.layer full e.mem e.run e.bound (Agree.containsWrite_mem plus)
    obtain ⟨_,add,a⟩ := d.after _ _ (Agree.containsWrite_mem plus)
    obtain ⟨_,take,m⟩ := d.after _ _ (Agree.containsWrite_mem minus)
    have stock : (Source.view mid).now.lookup "tokens" = some (cells old) :=
      (visible_lookup tokenAccess.1 _).trans ((d.priorField _ prior).trans
        ((Event.Evidence.same_field e.run unchanged).symm.trans tokens))
    have same : t.now.lookup "jointChoice" = mid.now.lookup "jointChoice" :=
      kept e.run e.bound d (by simpa using noAfter)
    have data : (Source.view mid).now.lookup "jointChoice" = some (packedSlips us) :=
      (visible_lookup access _).trans (same.symm.trans look)
    rw [forcedAdd,forcedTake,credit_exact stock data] at add
    rw [forcedTake,debit_exact (field_now data)] at take
    cases add
    cases take
    refine ⟨m,a,?_,exact_choice run⟩
    have ready := active_scope init prev (Position.reachable_position init prev)
    have bound := selected ready.current run
    rw [List.countP_map] at bound
    have same : paid ∘ Slip.encode = fun u => !u.credit.isEmpty && !u.debit.isEmpty := by
      funext u
      rcases u with ⟨_,_,plus,minus,_⟩
      cases plus <;> cases minus <;> simp [Function.comp_def,paid,Slip.encode,cells]
    rw [same,List.countP_eq_length_filter] at bound
    exact bound

/-- 只以真实制作、真实可达和提交地址为前提，不预设现场只有一个御神木。 -/
theorem reachable {c t} (reach : GameReach c t) (pc : t.pc = pcAt "五提交") :
    ∃ us, t.now.lookup "jointChoice" = some (packedSlips us) ∧
      (us.filter (fun u => !u.credit.isEmpty && !u.debit.isEmpty)).length ≤ 1 := by
  obtain ⟨us,_,look,_,_,_,h,_⟩ := recorded reach pc
  exact ⟨us,look,h⟩

def Simple (us : List Slip) := ∀ u ∈ us, Ordinary u
theorem ordinary_iff {u : Slip} : Ordinary u ↔ movesBoth u = false := by
  rcases u with ⟨_,_,xs,ys,_⟩
  cases xs <;> cases ys <;> simp [movesBoth,Ordinary]

theorem apart {us : List Slip} (count : (us.filter movesBoth).length ≤ 1) :
    Simple us ∨ ∃ u rest, movesBoth u = true ∧ us.Perm (u::rest) ∧ Simple rest := by
  induction us with
  | nil => exact .inl (by simp [Simple])
  | cons u us ih =>
    rw [List.filter_cons] at count
    split at count
    · next yes =>
      refine .inr ⟨u,us,yes,.refl _,?_⟩
      have empty : us.filter movesBoth = [] := List.eq_nil_of_length_eq_zero (by simpa using count)
      intro x m
      apply ordinary_iff.mpr
      exact Bool.eq_false_iff.mpr (fun h => by
        have hit := List.mem_filter.mpr ⟨m,h⟩
        rw [empty] at hit
        contradiction)
    · next no =>
      have here : Ordinary u := ordinary_iff.mpr (Bool.eq_false_iff.mpr no)
      have cons (xs : List Slip) (all : Simple xs) : Simple (u::xs) := by
        intro v hit
        rcases List.mem_cons.mp hit with rfl|m
        · exact here
        · exact all v m
      rcases ih count with all|⟨v,rest,yes,perm,all⟩
      · exact .inl (cons _ all)
      · exact .inr ⟨v,u::rest,yes,(perm.cons u).trans (.swap ..),cons _ all⟩

/-- 对真实写入的五提交表，所有转移均为同种一枚，普通扣减先取，新增不救短缺。
    原列只在定理中重排，真实选择和收支按原值保留。 -/
theorem transfers {c t} (reach : GameReach c t) (pc : t.pc = pcAt "五提交") :
    ∃ us old, t.now.lookup "jointChoice" = some (packedSlips us) ∧
      t.now.lookup "tokens" = some (cells old) ∧
      t.now.lookup "removes" = some (cells (debits us)) ∧
      t.now.lookup "adds" = some (cells (credits old us)) ∧
      ((Simple us ∧ credits old us = ordinaryGains us) ∨
        ∃ u rest z p k, us.Perm (u::rest) ∧ Simple rest ∧ UnitShift u (z,k) (p,k) ∧
          let n := measure (z,k) old
          let d := measure (z,k) (debits rest)
          let sent := min (n-d) 1
          (credits old us).Perm ((if sent = 1 then [((p,k),1)] else []) ++ ordinaryGains rest) ∧
          n - measure (z,k) (debits us) = (n-d) - sent) := by
  obtain ⟨us,old,lookup,tok,out,credited,count,all⟩ := recorded reach pc
  refine ⟨us,old,lookup,tok,out,credited,?_⟩
  rcases apart count with none|⟨u,rest,yes,perm,plain⟩
  · exact .inl ⟨none,ordinary none⟩
  obtain ⟨z,p,k,shift⟩ := (all u (perm.mem_iff.mpr (List.mem_cons_self ..))).resolve_left
    (fun ordinary => Bool.false_ne_true ((ordinary_iff.mp ordinary).symm.trans yes))
  exact .inr ⟨u,rest,z,p,k,perm,plain,shift,any_order perm shift plain⟩

/-- G3 全体真实单步。即使库存收支与耗护有条件选择，也先约束每个申请，
    不以本步产生正确的新库存为前提。 -/
theorem generated {c s t l} (reach : GameReach c s) (step : Machine.step program s l = .ok t) :
    ∃ n env, normalize program s = .ok (some n) ∧ l ∈ n.labels ∧
      execute program s n l = .ok t ∧ bindValues n.binding l.values = .ok env ∧
      Generated s t n.node (env ++ n.env) ∧ Ledger.Ready t.now := by
  obtain ⟨first,init,path⟩ := reach
  obtain ⟨n,norm,member,run⟩ := edge_iff.mp step
  obtain ⟨_,_,m,_⟩ := normalized_offer norm
  obtain ⟨env,_,bound,_⟩ := executed_event run
  refine ⟨n,env,norm,member,run,bound,?_,reachable_stock init (.extend path step)⟩
  have pc := Event.Evidence.pc_key init path norm
  have pos := fun (x : State) (r : Reach program first x) => Position.reachable_position init r
  have scope := fun (x : State) (r : Reach program first x) => active_scope init r (pos _ r)
  have ready := reachable_stock init path
  apply generated_requests init path pos m pc
  intro here b read
  change n.node.key ∈ powerBills ++ friendlyBills at here
  rcases List.mem_append.mp here with powers|friends
  · exact power_ready Invariant.installed_verify init path ready scope ⟨_,powers,pc⟩ read
  · exact friendly_ready Invariant.installed_verify init path ready scope ⟨_,friends,pc⟩ read

#print axioms generated
#print axioms reachable
#print axioms transfers
end Rule.TransferReview
