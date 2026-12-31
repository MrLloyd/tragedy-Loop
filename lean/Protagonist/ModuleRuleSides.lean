import Protagonist.ModuleForget
import Rules.ProgressChoose

/-! 从同一合法原始制作反查 F2 已验证的主副线。只读正式 F1 目录，不假设生成器
    给出的结构名必然正确。 -/
namespace Joint.ModuleSupport
open Rule Rule.Casting Rule.Deal.Evidence Rule.Space.Cost Rule.Space.Safety Rule.Progress
  Rule.Machine CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def hasSides : V → Bool
  | .pair (.key "模组" _) (.pair (.key "规则" _) (.pair (.b _) _)) => true
  | _ => false

theorem shapes : (Rule.Progress.items Constants.rules).all hasSides = true := by decide +kernel

def RuleSide (m name : String) (b : Bool) :=
  ∃ other, V.pair (.key "模组" m) (.pair (.key "规则" name) (.pair (.b b) other)) ∈
    Rule.Progress.items Constants.rules

def sideKeys (b : Bool) :=
  (Rule.Progress.items Constants.rules).filterMap fun
    | .pair _ (.pair (.key _ k) (.pair (.b main) _)) => if main == b then some k else none
    | _ => none

theorem RuleSide.listed {m name b} (mem : RuleSide m name b) : name ∈ sideKeys b := by
  obtain ⟨x,h⟩ := mem
  exact List.mem_filterMap.mpr ⟨_,h,by simp⟩

theorem disjointSides : ∀ x ∈ sideKeys true, x ∉ sideKeys false := by
  have all : (sideKeys true).all (fun a => !(sideKeys false).contains a) = true := by decide +kernel
  exact fun x mem => by simpa using List.all_eq_true.mp all x mem

theorem rule_found {lib s env x out m} (run : eval lib s env
    (inScope Constants.rules Constants.ruleRowT) = .ok out)
    (mem : Has x out) (moduleName : s.now.lookup "m" = some (.key "模组" m)) :
    ∃ k b other, x = .pair (.key "模组" m) (.pair (.key "规则" k) (.pair (.b b) other)) ∧
      RuleSide m k b := by
  obtain ⟨inRows,z,good⟩ := presented run mem
  have shape := List.all_eq_true.mp shapes _ inRows
  unfold hasSides at shape
  split at shape
  · rename_i n k b other eq
    obtain ⟨_,first,second⟩ := equal_values good
    rw [field_now moduleName] at second
    cases second
    simp only [v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,need,Unary.apply,
      Bind.bind,Except.bind,Except.ok.injEq,V.key.injEq] at first
    obtain ⟨_,rfl⟩ := first
    exact ⟨_,_,_,rfl,_,inRows⟩
  · contradiction

theorem checked_main {r m y} (valid : Valid r)
    (mode : (validView r).now.lookup "m" = some (.key "模组" m))
    (lookup : (validView r).now.lookup "y" = some (.key "规则" y)) : RuleSide m y true := by
  have ok := (mandatory_checks valid).1
  unfold selectionOK at ok
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  obtain ⟨_,_,a,prev,table,mem,good⟩ := any_witness test
  change eval candidates _ _ (expr "F1.规则") = _ at table
  rw [unit_call selection_link] at table
  obtain ⟨k,b,other,rfl,validRow⟩ := rule_found table (x := a) ⟨_,_,_,rfl,mem⟩ mode
  obtain ⟨isMain,same⟩ := checked_both good
  obtain ⟨_,row,eq⟩ := equal_values same
  rw [field_now lookup] at eq
  cases eq
  simp only [isY,ruleId,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
    beq_self_eq_true,need,Unary.apply,Bind.bind,Except.bind,Except.ok.injEq,V.b.injEq,
    V.key.injEq,true_and] at isMain row
  subst b k
  exact validRow

theorem checked_side {r m names} (valid : Valid r)
    (mode : (validView r).now.lookup "m" = some (.key "模组" m))
    (lookup : (validView r).now.lookup "x" = some (.many .seq ruleT
      (List.map (V.key "规则") names))) : ∀ name ∈ names, RuleSide m name false := by
  have ok := (mandatory_checks valid).1
  unfold selectionOK at ok
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
  obtain ⟨_,_,xs,each⟩ := all_witness test
  rw [field_now lookup] at xs
  cases xs
  intro name here
  obtain ⟨_,_,a,prev,table,mem,good⟩ := any_witness
    (each _ (List.mem_map_of_mem (f:=V.key "规则") here))
  change eval candidates _ _ (expr "F1.规则") = _ at table
  rw [unit_call selection_link] at table
  obtain ⟨k,b,other,rfl,validRow⟩ := rule_found table (x := a) ⟨_,_,_,rfl,mem⟩ mode
  obtain ⟨isSide,same⟩ := checked_both good
  obtain ⟨_,row,eq⟩ := equal_values same
  simp [v,eval.eq_2,List.lookup_cons,need] at eq
  cases eq
  simp only [no,isY,ruleId,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
    beq_self_eq_true,need,Unary.apply,Bind.bind,Except.bind,Except.ok.injEq,V.b.injEq,
    V.key.injEq,true_and] at isSide row
  cases b <;> first | contradiction | exact row ▸ validRow


structure Sides (m : String) (p : Structure) : Prop where
  main : RuleSide m p.y true
  other : ∀ k ∈ p.x, RuleSide m k false

theorem sides_valid {s g d} (ok : Casting.Valid (CastWire.expected s g d)) :
    Sides s.m g.p := by
  have mode : (validView (CastWire.expected s g d)).now.lookup "m" =
      some (.key "模组" s.m) :=
    (visible_lookup (show grant Casting.schema 0 .now "m" = some scopeT by decide +kernel) _).trans rfl
  refine ⟨checked_main ok mode ?_,checked_side ok mode ?_⟩
  · exact (visible_lookup (show grant Casting.schema 0 .now "y" = some ruleT by decide +kernel) _).trans rfl
  · exact (visible_lookup (show grant Casting.schema 0 .now "x" = some (seqT ruleT) by decide +kernel) _).trans rfl

theorem sides_actual {s g d cap i q first} (dec : Decoded s g cap i d)
    (init : Start q (d.json s g) first) : Sides s.m g.p :=
  sides_valid (parsed_ok dec init)

variable {m k : String} {p : Structure}

theorem Sides.main_only (s : Sides m p) (known : k ∈ sideKeys true) : k ∉ p.x :=
  fun mem => disjointSides k known (s.other k mem).listed

theorem Sides.side_only (s : Sides m p) (known : k ∈ sideKeys false) : p.y ≠ k :=
  fun eq => disjointSides p.y s.main.listed (eq.symm ▸ known)

theorem Sides.main_selected (s : Sides m p) (known : k ∈ sideKeys true) :
    (p.y :: p.x).contains k = (p.y == k) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.mem_cons,beq_iff_eq,or_iff_left (s.main_only known)]
  exact eq_comm

theorem Sides.side_selected (s : Sides m p) (known : k ∈ sideKeys false) :
    (p.y :: p.x).contains k = p.x.contains k := by
  apply Bool.eq_iff_iff.mpr
  simp [Ne.symm (s.side_only known)]

theorem Sides.main_eval (s : Sides m p) (known : k ∈ sideKeys true) :
    ((p.y :: p.x).map (V.key "规则")).contains (.key "规则" k) = (p.y == k) := by
  rw [← s.main_selected known]
  apply Bool.eq_iff_iff.mpr
  simp

theorem Sides.side_eval (s : Sides m p) (known : k ∈ sideKeys false) :
    ((p.y :: p.x).map (V.key "规则")).contains (.key "规则" k) = p.x.contains k := by
  rw [← s.side_selected known]
  apply Bool.eq_iff_iff.mpr
  simp

end Joint.ModuleSupport
