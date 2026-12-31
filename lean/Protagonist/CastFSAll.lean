import Protagonist.CastFSOrder
namespace Joint.CastStage.FSTable
open Rule SlotValid
open Rule.Casting hiding card
set_option maxRecDepth 30000
set_option maxHeartbeats 1700000

theorem allFS : (Make.structures "FS").all (fun p => reduced p) = true := by
  simp only [reduced,stockAt,
    show chunk = fun snap x => content (eval (deps.drop 4) snap (("面",x)::unitRow) body) from rfl,
    extra,body,slotExpr,frontList,suppliedExpr,contrib_slot,contrib_given,contributionExpr,
    choice,rules_read,identities_read,inScope,selected,flat,collect,Casting.keep,unique,ruleId,
    ruleSlots,idName,idCap,single,role,rule,ex,both,lt,present,no,Casting.get,acc,v,f,
    E.one,E.empty,E.n,E.b,E.key,E.cat,E.eq,E.first,E.second,E.pair,E.has,
    eval.eq_1,eval.eq_2,eval.eq_3,eval.eq_4,eval.eq_5,eval.eq_6,eval.eq_7,eval.eq_8,compare_key,test_member]
  decide +kernel

theorem rows {ps qs : List Structure} (h : ps.mapM (Make.loadSlots "FS") = .ok qs)
    (allRows : ps.all (fun p => reduced p) = true) :
    qs.all testTable = true := by
  induction ps generalizing qs with
  | nil => cases h; rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q,a,rest⟩ := SlotBridge.bindOK.mp h
    obtain ⟨_,b,e⟩ := SlotBridge.bindOK.mp rest
    cases e
    rw [List.all_cons] at allRows ⊢
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp allRows
    rw [reduction a,first,ih b more]
    rfl

theorem loaded {p} (mem : p ∈ loadedFS.toOption.getD []) :
    fsStructure p = true ∧ fsFronts p = true := by
  cases e : loadedFS with
  | error => rw [e] at mem; cases mem
  | ok ps =>
    rw [e] at mem
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (rows e allFS) p mem)

theorem generated {q : Query} {p : Plan} {page : Panel} {i k c}
    (made : makePlan q = .ok p) (fs : p.seed.m = "FS")
    (pos : atPage (p.panels c) i = some (page,k)) :
    fsStructure page.input.p = true ∧ fsFronts page.input.p = true :=
  loaded (from_loaded made fs (panel_plan (located pos)))

end Joint.CastStage.FSTable
