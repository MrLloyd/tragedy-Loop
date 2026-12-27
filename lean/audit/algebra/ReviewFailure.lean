import Rules.PowerRequests
import Rules.Reachability

/-! F4/36.3。五、九任意提交共用两个出口字段。由实装各行和实际入边推出
    任意提交中的失败请求必与空死亡请求同行，故同次提交不会并报主死和失败。 -/
namespace Rule.FailureReview
open Machine Casting Deal Deal.Evidence Progress Round Space.Cost Space.Safety Ledger.Power
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def nothing := V.many .bag Death.requestTy []
def Exclusive : Nat → V → Prop
  | 0, .pair u v => u = nothing ∨ v = .b false
  | n+1, .pair _ v => Exclusive n v
  | _, _ => False

def fieldsOK : Nat → E → Bool
  | 0,.bin .pair u v => sameE u Death.empty || sameE v (.b false)
  | n+1,.bin .pair _ v => fieldsOK n v
  | _,_ => false

theorem exclusive {n e} (h : fieldsOK n e = true) {lib s env u}
    (run : eval lib s env e = .ok u) : Exclusive n u := by
  induction n,e using fieldsOK.induct generalizing u with
  | case1 a b =>
    obtain ⟨_,_,p,q,rfl⟩ := Agree.pair_run run
    rw [fieldsOK,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [sameE_eq h,Death.empty,E.empty,eval.eq_1] at p
      cases p
      exact .inl rfl
    · rw [sameE_eq h,E.b,eval.eq_1] at q
      cases q
      exact .inr rfl
  | case2 n a b ih =>
    obtain ⟨_,_,_,q,rfl⟩ := Agree.pair_run run
    exact ih h q
  | case3 => rw [fieldsOK] at h <;> first | contradiction | assumption

def tableOK : E → Bool
  | .lit (.many .seq _ []) => true
  | .cond _ a b => tableOK a && tableOK b
  | .bin .append a b => tableOK a && tableOK b
  | .fold i a _ (.lit (.many .seq _ [])) (.bin .append (.var k) b) =>
    i != a && k == a && tableOK b
  | .un (.one .seq) x => fieldsOK 6 x
  | _ => false

theorem table {e} (h : tableOK e = true) {lib s env u} (run : eval lib s env e = .ok u)
    {x} (m : Has x u) : Exclusive 6 x := by
  induction e using tableOK.induct generalizing env u with
  | case1 => exact False.elim (void run m)
  | case2 _ _ _ ih ib =>
    rw [tableOK,Bool.and_eq_true] at h
    rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
    · exact ih h.1 yes m
    · exact ib h.2 no m
  | case3 _ _ ih ib =>
    rw [tableOK,Bool.and_eq_true] at h
    rcases Agree.from_cat run m with ⟨_,e,hit⟩|⟨_,e,hit⟩
    · exact ih h.1 e hit
    · exact ib h.2 e hit
  | case4 _ _ _ _ _ _ ih =>
    simp only [tableOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    obtain ⟨_,_,_,e,hit⟩ := Agree.from_flat h.1.1 h.1.2 run m
    exact ih h.2 e hit
  | case5 a => exact exclusive h (Agree.one_run run m)
  | case6 => rw [tableOK] at h <;> first | contradiction | assumption

theorem allRows : tableOK powersTable = true := by decide +kernel

def selected := E.call "G12.声明" Flow.x
theorem declared {s env out}
    (run : eval program.library s env selected = .ok out) : Exclusive 5 out := by
  have pos : locate "G12.声明" program.library = some
      (⟨"G12.声明","输入",optionT,.pair stampT payloadT,actTaken⟩,program.library.drop 2) := by rfl
  rw [selected,eval.eq_9,pos] at run
  obtain ⟨input,_,decl⟩ := ok_bind run
  change eval (program.library.drop 2) s [("输入",input)] actTaken = .ok out at decl
  unfold actTaken at decl
  refine lookup_safe (Exclusive 5) ?_ ?_ (by decide) decl
  · intro rows e k d hit
    have pos2 : locate "G12.J任意" (program.library.drop 2) =
        some (pureDef "G12.J任意" (seqT powerT) powersTable,program.library.drop 3) := by rfl
    rw [actTable,expr,eval.eq_9,pos2] at e
    obtain ⟨a,_,e⟩ := ok_bind e
    exact table allRows (env:=[("_单位",a)]) (lib:=program.library.drop 3) (s:=s) e hit
  · intro initial e
    exact exclusive (by decide +kernel) e

theorem tail {lib s env e n}
    (sound : ∀ v, eval lib s env e = .ok v → Exclusive (n+1) v)
    (u) (run : eval lib s env e.second = .ok u) : Exclusive n u := by
  rw [E.second,eval.eq_4] at run
  obtain ⟨q,seen,rest⟩ := ok_bind run
  cases q <;> try contradiction
  cases rest
  exact sound _ seen

def request := selected.second.second.second.second.second
theorem issued {s env ds flag}
    (bag : eval program.library s env request.first = .ok ds)
    (ask : eval program.library s env request.second = .ok flag) :
    ds = nothing ∨ flag = .b false := by
  rw [E.first,eval.eq_4] at bag
  obtain ⟨v,same,one⟩ := ok_bind bag
  rw [E.second,eval.eq_4,same] at ask
  have ok : Exclusive 0 v := by
    unfold request at same
    exact tail (tail (tail (tail (tail (fun _ => declared))))) _ same
  cases v <;> try contradiction
  cases one
  cases ask
  exact ok

def alternative := E.cond dayOver (Death.loss Stock.nowId) Death.empty
def writes (n : Node) (g : E) : Target → Bool
  | .nested => false
  | .jump "任意提交" =>
    sameE g isAct &&
    Agree.containsWrite n.effect.patch "askFailure" (.cond isAct request.second (f "askFailure")) &&
    (Agree.containsWrite n.effect.patch "deathRequests" (.cond isAct request.first (f "deathRequests")) ||
     Agree.containsWrite n.effect.patch "deathRequests" (.cond isAct request.first alternative))
  | _ => true
theorem wired : program.nodes.all (fun n =>
    n.effect.exits.all (fun e => writes n e.1 (target e.2))) = true := by decide +kernel

theorem landing {lib s env tail out n g} (m : n ∈ program.nodes) (e : (g,out) ∈ n.effect.exits)
    (landed : Machine.transfer lib s env tail out = .ok (pcAt "任意提交")) :
    writes n g (.jump "任意提交") = true := by
  have safe : writes n g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp wired n m) (g,out) e
  match out with
  | .push (.unit ⟨_,[]⟩) => cases landed; exact safe
  | .endGame _ =>
    rw [Machine.transfer] at landed
    obtain ⟨_,_,h⟩ := ok_bind landed
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

/-- 实际程序仅在任意提交可读同一项的两字段。记录失败时，死亡请求袋必为空。 -/
theorem reachable {c t} (reach : GameReach c t) (pc : t.pc = pcAt "任意提交") :
    t.now.lookup "deathRequests" = some nothing ∨ t.now.lookup "askFailure" = some (.b false) := by
  obtain ⟨first,init,path⟩ := reach
  cases path with
  | initial =>
    rw [(Finale.initial_control init).2] at pc
    exact False.elim ((by decide : "首队长" ≠ "任意提交") (same_pc pc))
  | @extend s t l prev edge =>
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    obtain ⟨row,g,out,bound,hit,active,land⟩ := Agree.taken_exit exec
    rw [pc] at land
    have info := landing mem hit land
    change (sameE g isAct &&
      Agree.containsWrite n.node.effect.patch "askFailure" (.cond isAct request.second (f "askFailure")) &&
      (Agree.containsWrite n.node.effect.patch "deathRequests" (.cond isAct request.first (f "deathRequests")) ||
       Agree.containsWrite n.node.effect.patch "deathRequests" (.cond isAct request.first alternative))) = true at info
    simp only [Bool.and_eq_true,Bool.or_eq_true] at info
    obtain ⟨⟨test,ask⟩,bag⟩ := info
    have got : ∃ other, ("deathRequests", E.cond isAct request.first other) ∈ n.node.effect.patch := by
      rcases bag with a|a <;> exact ⟨_,Agree.containsWrite_mem a⟩
    obtain ⟨_,q⟩ := got
    have full := (Invariant.reachable_layout init prev).1
    obtain ⟨mid,ids,prep,d⟩ := Source.layer full mem exec bound q
    obtain ⟨_,add,a⟩ := d.after _ _ q
    obtain ⟨_,flag,b⟩ := d.after _ _ (Agree.containsWrite_mem ask)
    rw [sameE_eq test,Agree.act_fixed _ _ (Source.view mid)] at active
    rw [Death.eval_cond active,if_pos rfl] at add flag
    rcases issued add flag with noDeaths|noFail
    · exact .inl (a.trans (congrArg some noDeaths))
    · exact .inr (b.trans (congrArg some noFail))

#print axioms reachable
end Rule.FailureReview
