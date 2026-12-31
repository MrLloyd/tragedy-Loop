import Protagonist.ModuleRuleSides
import Protagonist.CastFSOrder
import Protagonist.ModuleFaceRead

/-! 从 F1 目录的贡献、F2 限额拆分、附参和局外人约束追溯表里来源。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Deal
  Rule.Deal.Evidence Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 3100000

def nativeRoles (m : String) := ["平民","杀手","主谋","因果残片"] ++ Make.identities m

def nativePair (m : String) : V → Bool
  | .pair (.key "身份" x) (.just (.key "身份" y)) =>
    (nativeRoles m).contains x && ((nativeRoles m).contains y && m == "AHR")
  | .pair (.key "身份" x) (.null _) => (nativeRoles m).contains x
  | _ => false

def catalogNative : V → Bool
  | .pair (.key "模组" m) (.pair _ (.pair _ (.pair _ (.many _ _ slots)))) =>
    slots.all fun
      | .pair face _ => nativePair m face
      | _ => false
  | _ => false

theorem roles_in_rules : (Rule.Progress.items Constants.rules).all catalogNative = true := by
  decide +kernel

theorem key_module {m} (mem : "密钥" ∈ nativeRoles m) : m = "LL" := by
  have actual : "密钥" ∈ Make.identities m := by simpa [nativeRoles] using mem
  have table : (Make.table Constants.identities).all fun
      | .pair (.key _ k) (.pair _ (.pair (.key _ y) _)) => y != "密钥" || k == "LL"
      | _ => true := by decide +kernel
  obtain ⟨row,seen,hit⟩ := List.mem_filterMap.mp actual
  have entry := List.all_eq_true.mp table _ seen
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  rename_i eq
  rw [← beq_iff_eq.mp eq];simpa using entry

variable {s : Snapshot} {lib : Library} {env : Row} {m : String} {out x : V}

theorem source_face (mode : s.now.lookup "m" = some (.key "模组" m))
    (run : eval (SlotValid.deps.drop 6) s SlotValid.unitRow contributionExpr = .ok out)
    (mem : Has x out) : ∃ face src, x = .pair face src ∧ nativePair m face = true := by
  obtain ⟨rows,row,prev,vs,chosen,in_chosen,slots,inside⟩ := Ledger.Power.flat_member run mem
  rw [FSTable.choice] at chosen
  obtain ⟨all,_,rules,in_rows,_⟩ := Agree.kept chosen in_chosen
  rw [FSTable.rules_read] at rules
  have actual := (presented rules in_rows).1
  obtain ⟨k,b,rest,rfl,_⟩ := rule_found rules in_rows mode
  obtain ⟨list,item,prior,part,read,in_list,build,good⟩ := Ledger.Power.flat_member slots inside
  have test := List.all_eq_true.mp roles_in_rules _ actual
  unfold catalogNative at test
  split at test <;> try contradiction
  rename_i title _ _ _ _ _ eq
  cases eq
  simp only [ruleSlots,E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,
    if_true,need,Bind.bind,Except.bind,Unary.apply] at read
  cases read
  obtain ⟨_,_,_,e,h⟩ := in_list
  cases e
  have paired := List.all_eq_true.mp test _ h
  split at paired <;> try contradiction
  rw [eval.eq_7] at build
  obtain ⟨num,_,step⟩ := ok_bind build
  obtain ⟨_,_,ys,e,used⟩ := good
  rcases or_cond step with ⟨_,yes⟩|⟨_,no⟩
  · rw [E.one,eval.eq_4] at yes
    obtain ⟨res,mk,one⟩ := ok_bind yes
    cases one;cases e
    obtain rfl := List.mem_singleton.mp used
    rw [E.pair,eval.eq_5] at mk
    obtain ⟨_,fst,more⟩ := ok_bind mk
    obtain ⟨src,_,last⟩ := ok_bind more
    simp [E.first,v,eval.eq_4,eval.eq_2,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at fst
    cases fst;cases last
    exact ⟨_,_,rfl,paired⟩
  · rw [E.empty,eval.eq_1] at no;cases no;cases e;contradiction

theorem from_unique {source} (run : eval lib s env (Casting.unique source) = .ok out)
    (mem : Has x out) : ∃ rows, eval lib s env source = .ok rows ∧ Has x rows := by
  rw [Casting.unique,eval.eq_4,eval.eq_4] at run
  obtain ⟨_,trace,last⟩ := ok_bind run
  obtain ⟨v,read,pack⟩ := ok_bind trace
  refine ⟨v,read,?_⟩
  cases v <;> try contradiction
  cases pack;cases last
  obtain ⟨_,_,_,e,h⟩ := mem
  cases e
  exact ⟨_,_,_,rfl,List.mem_mergeSort.mp ((mem_uniq ..).mp h)⟩

theorem project_face (mode : s.now.lookup "m" = some (.key "模组" m))
    (run : eval (SlotValid.deps.drop 4) s env (Casting.unique FSTable.frontList) = .ok out)
    (mem : Has x out) : nativePair m x = true := by
  obtain ⟨_,src,seen⟩ := from_unique run mem
  obtain ⟨_,row,prev,vs,contrib,selected,one,kind,ty,ys,eq,inside⟩ :=
    Ledger.Power.flat_member src seen
  rw [FSTable.contrib_slot] at contrib
  obtain ⟨face,_,rfl,ok⟩ := source_face mode contrib selected
  simp only [v,E.one,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,if_true,
    need,Unary.apply,Bind.bind,Except.bind] at one
  cases one;cases eq
  exact (List.mem_singleton.mp inside).symm ▸ ok

theorem from_replicate {u w} (run : eval lib s env (.bin .replicate u w) = .ok out)
    (mem : Has x out) : eval lib s env w = .ok x := by
  rw [eval.eq_5] at run
  obtain ⟨v,_,rest⟩ := ok_bind run
  obtain ⟨obj,read,done⟩ := ok_bind rest
  cases v <;> try contradiction
  cases done
  obtain ⟨_,_,_,e,h⟩ := mem
  cases e
  exact (List.mem_replicate.mp h).2.symm ▸ read

theorem contains_face {y w face} (run : eval lib s env (y.pair w) = .ok x)
    (read : eval lib s env y = .ok face) : ∃ b, x = V.pair face b := by
  rw [E.pair,eval.eq_5,read] at run
  obtain ⟨b,_,done⟩ := ok_bind (show (eval lib s env w >>= fun v => Binary.pair.apply face v) = .ok x from run)
  exact ⟨b,(Except.ok.inj done).symm⟩

theorem portion {face prior}
    (run : eval (SlotValid.deps.drop 4) s (("面",face)::("累计.面",prior)::SlotValid.unitRow)
      FSTable.body = .ok out) (mem : Has x out) : ∃ b, x = V.pair face b := by
  unfold FSTable.body at run
  dsimp only [slotExpr,flat,E.cat] at run
  rw [eval.eq_7] at run
  obtain ⟨src,_,rest⟩ := ok_bind run
  rw [eval.eq_7] at rest
  obtain ⟨count,_,next⟩ := ok_bind rest
  rw [eval.eq_7] at next
  obtain ⟨cap,_,result⟩ := ok_bind next
  rcases or_cond result with ⟨_,capped⟩|⟨_,split⟩
  · apply contains_face (from_replicate capped mem)
    rw [v,eval.eq_2];rfl
  obtain ⟨rows,one,acc,vals,_,_,repeated,has⟩ := Ledger.Power.flat_member split mem
  apply contains_face (from_replicate repeated has)
  rw [v,eval.eq_2];rfl

end Joint.ModuleSupport.Real
