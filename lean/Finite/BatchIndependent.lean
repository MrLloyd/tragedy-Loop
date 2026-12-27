import Finite.BatchChain

/-! 一个可计算的独立性证据。仅检测对收集累加器的引用。
    绑定变量同名时保守拒绝，不影响顺序折叠。 -/
namespace Rule.SameBatch

def avoids (key : String) : E → Bool
  | .var name => name != key
  | .lit _ | .field .. => true
  | .call _ x | .un _ x => avoids key x
  | .bin _ x y | .bind _ x y => avoids key x && avoids key y
  | .cond x y z | .fold _ _ x y z => avoids key x && avoids key y && avoids key z

theorem omission (lib : Library) (s : Snapshot) (key : String) (a : V) (env : Row)
    (e : E) (free : avoids key e) (pre : Row) :
    eval lib s (pre ++ ((key,a)::env)) e = eval lib s (pre ++ env) e := by
  induction e generalizing pre with
  | lit x | field w x => simp only [eval]
  | var x =>
    have n : (x == key) = false := by simpa [avoids] using free
    simp only [eval.eq_2,List.lookup_append,List.lookup_cons,n]
  | un op x ih => rw [eval.eq_4,eval.eq_4,ih free]
  | bin op x y ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp free
    rw [eval.eq_5,eval.eq_5,ix a,iy b]
  | cond x y z ix iy iz =>
    simp only [avoids,Bool.and_eq_true] at free
    rw [eval.eq_6,eval.eq_6,ix free.1.1,iy free.1.2,iz free.2]
  | bind n x y ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp free
    have h := fun v => iy b ((n,v)::pre)
    simp only [List.cons_append] at h
    simp only [eval.eq_7,ix a,h]
  | fold i j x y z ix iy iz =>
    simp only [avoids,Bool.and_eq_true] at free
    have h := fun u v => iz free.2 ((i,u)::(j,v)::pre)
    simp only [List.cons_append] at h
    simp only [eval.eq_8,ix free.1.1,iy free.1.2,h]
  | call k x ih => simp only [eval.eq_9,ih free]

theorem independent {name : String} {term : E}
    (checked : avoids ("累计." ++ name) term) : Independent name term :=
  fun lib s env x pre => omission lib s _ pre env _ checked [(name,x)]

theorem isolation_independent : Independent "当事序" Event.other := by
  apply independent
  decide

theorem selected_independent : Independent "取参数" (E.var "取参数").second := by
  apply independent
  decide

theorem curse_independent :
    match Dusk.curseGroups with
    | .fold name _ _ _ (.bin .append _ (.un (.one .seq) term)) => Independent name term
    | _ => False := by
  simp only [Dusk.curseGroups,Casting.collect,Casting.flat,E.cat,E.one]
  apply independent
  decide

end Rule.SameBatch
