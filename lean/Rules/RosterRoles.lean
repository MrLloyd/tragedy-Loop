import Rules.EventRoster
import Rules.ProgressSplit

/-! F2 与 G5。制作、复制和十周年覆盖均保留角色键。只有临时工增加一个
    衍生键。该性质沿开局、复原和决战准备三处实际写入归纳。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace RoleMap

theorem flat_keys_aux {lib s env name body t out} {xs zs : List V} {keys : V → List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat body)) (.many .seq t zs) = .ok out)
    (one : ∀ x ∈ xs, ∀ vs, Produced lib s env name body x vs → vs.map Invariant.key = keys x) :
    ∃ ys, out = .many .seq t (zs ++ ys) ∧ ys.map Invariant.key = xs.flatMap keys := by
  induction xs generalizing zs with
  | nil =>
    cases run
    exact ⟨[],by rw [List.append_nil],rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    rw [E.cat,eval.eq_5] at step
    obtain ⟨_,prior,h⟩ := ok_bind step
    have ne : ("累计." ++ name == name) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have z := congrArg String.length (beq_iff_eq.mp eq)
      simp at z
      exact (by decide : "累计.".length ≠ 0) z
    simp only [acc,v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need] at prior
    cases prior
    obtain ⟨u,code,pair⟩ := ok_bind h
    cases u <;> try contradiction
    case many k typ vs =>
      cases pair
      obtain ⟨ys,e,tail⟩ := ih (zs:=zs ++ vs) rest (fun i m => one _ (List.mem_cons_of_mem _ m))
      have head := one x (List.mem_cons_self ..) vs ⟨_,_,_,code⟩
      exact ⟨vs ++ ys,by simp [e],by simp only [List.map_append,List.flatMap_cons,head,tail]⟩

theorem flat_keys {lib s env name source t body out} {keys : V → List V}
    (run : eval lib s env (flat name source t body) = .ok out)
    (one : ∀ x vs, Produced lib s env name body x vs → vs.map Invariant.key = keys x) :
    ∃ a xs ys, eval lib s env source = .ok (.many .seq a xs) ∧ out = .many .seq t ys ∧
      ys.map Invariant.key = xs.flatMap keys := by
  rw [flat,eval.eq_8] at run
  obtain ⟨_,value,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  obtain ⟨_,q,rest⟩ := ok_bind rest
  cases q
  obtain ⟨ys,eq,same⟩ := flat_keys_aux (zs:=[]) rest (fun x _ => one x)
  exact ⟨_,_,ys,value,eq,same⟩

theorem collect_keys {lib s env name source t body out}
    (run : eval lib s env (collect name source t body) = .ok out)
    (one : ∀ x tail y, eval lib s ((name,x)::tail) body = .ok y →
      Invariant.key y = Invariant.key x) :
    ∃ a xs ys, eval lib s env source = .ok (.many .seq a xs) ∧ out = .many .seq t ys ∧
      ys.map Invariant.key = xs.map Invariant.key := by
  obtain ⟨a,xs,ys,src,eq,keys⟩ := flat_keys (keys := fun x => [Invariant.key x]) run (by
    rintro x vs ⟨_,_,_,h⟩
    rw [E.one,eval.eq_4] at h
    obtain ⟨y,e,mk⟩ := ok_bind h
    cases mk
    exact congrArg (fun a => [a]) (one x _ y e))
  exact ⟨a,xs,ys,src,eq,keys.trans (ids_map xs).symm⟩

theorem keep_key {lib s env name x y body}
    (e : eval lib s ((name,x)::env) ((v name).first.pair body) = .ok y) :
    Invariant.key y = Invariant.key x := by
  rw [E.pair,eval.eq_5] at e
  obtain ⟨a,read,rest⟩ := ok_bind e
  obtain ⟨_,_,made⟩ := ok_bind rest
  cases made
  simp only [E.first,v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Bind.bind,
    Except.bind] at read
  cases x <;> cases read
  rfl

def spawn (a : V) : List V :=
  if a = .key "卡" "临时工" then [a,.key "卡" "临时工？"] else [a]

theorem expand {xs : List V} (nodup : xs.Nodup) :
    (xs.flatMap spawn).Perm (if V.key "卡" "临时工" ∈ xs then V.key "卡" "临时工？" :: xs else xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nodup
    specialize ih tail
    rw [List.flatMap_cons,spawn]
    by_cases h : x = V.key "卡" "临时工"
    · subst x
      simp only [fresh,↓reduceIte,List.mem_cons,true_or,List.cons_append,List.nil_append] at ih ⊢
      exact (ih.cons _ |>.cons _).trans (.swap _ _ _)
    · simp only [h,Ne.symm h,List.mem_cons,false_or,↓reduceIte,List.cons_append,List.nil_append]
      by_cases mem : V.key "卡" "临时工" ∈ xs
      · rw [if_pos mem] at ih ⊢
        exact (ih.cons x).trans (.swap _ _ _)
      · rw [if_neg mem] at ih ⊢
        exact ih.cons x

theorem copies {lib s env out} (run : eval lib s env baseExpr = .ok out) :
    ∃ xs, out = .many .seq castT xs ∧ xs.map Invariant.key = Invariant.names s.now := by
  unfold baseExpr at run
  obtain ⟨_,_,ys,src,rfl,same⟩ := collect_keys run (by
    intro x tail y step
    rcases or_cond step with ⟨_,yes⟩|⟨_,no⟩
    · exact keep_key yes
    · simp [v,eval.eq_2,List.lookup_cons,need] at no
      rw [no])
  refine ⟨_,rfl,?_⟩
  rw [roster,f,eval.eq_3] at src
  simp only [readAt,need] at src
  split at src <;> try contradiction
  next h => cases src; simp only [same,Invariant.names,Invariant.items,h]

def rotation (reset : Bool) := if reset then "G5.重装" else "G5.初始身份"
def table (reset : Bool) := Progress.after program.library (rotation reset)
def faces (reset : Bool) := Progress.after (table reset) "F2.f₀"

theorem links (reset : Bool) :
    Linked program.library (rotation reset) "_单位" (coverTemp reset) ∧
    Linked (table reset) "F2.f₀" "_单位" roleExpr ∧
    Linked (faces reset) "F2.复制" "_单位" baseExpr := by
  cases reset <;> exact ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem cast_keys {s env out} (reset : Bool) (run : eval (table reset) s env roles = .ok out) :
    ∃ xs, out = .many .seq ordT xs ∧ xs.map Invariant.key = Invariant.names s.now := by
  change eval _ _ _ (expr "F2.f₀") = _ at run
  rw [unit_call (links reset).2.1,roleExpr] at run
  obtain ⟨_,_,ys,src,rfl,same⟩ := collect_keys run (fun _ _ _ e => keep_key e)
  change eval (faces reset) _ _ (expr "F2.复制") = _ at src
  rw [unit_call (links reset).2.2] at src
  obtain ⟨xs,eq,keys⟩ := copies src
  cases eq
  exact ⟨_,rfl,same.trans keys⟩

theorem role_write {s env out} (reset : Bool)
    (run : eval program.library s env (expr (rotation reset)) = .ok out)
    (unique : (Invariant.names s.now).Nodup) :
    ∃ ys, out = .many .seq ordT ys ∧ (ys.map Invariant.key).Perm (Invariant.entities s.now) := by
  rw [unit_call (links reset).1,coverTemp] at run
  obtain ⟨_,xs,ys,src,rfl,same⟩ := flat_keys (keys := fun x => spawn (Invariant.key x)) run (by
    rintro x vs ⟨prev,k,t,step⟩
    rcases or_cond step with ⟨test,yes⟩|⟨test,no⟩
    · simp only [v,card,E.key,E.eq,E.first,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,
        beq_self_eq_true,need,Bind.bind,Except.bind] at test
      cases x <;> try contradiction
      case pair who id =>
        simp [Unary.apply,Binary.apply,Pure.pure,Except.pure] at test
        subst who
        cases reset <;> simp [common,single,role,card,v,E.key,E.cat,E.pair,E.first,E.second,E.one,
          eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,
          Unary.apply,Binary.apply,Pure.pure,Except.pure,V.pack,arrange] at yes <;>
          simp [← yes.2.2,Invariant.key,spawn]
    · simp only [v,card,E.key,E.eq,E.first,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,
        beq_self_eq_true,need,Bind.bind,Except.bind] at test
      cases x <;> try contradiction
      case pair who id =>
        simp [Unary.apply,Binary.apply,Pure.pure,Except.pure] at test
        simp [v,E.one,eval.eq_4,eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at no
        simp [← no.2.2,Invariant.key,spawn,test])
  obtain ⟨_,eq,keys⟩ := cast_keys reset src
  cases eq
  refine ⟨_,rfl,?_⟩
  rw [same,show xs.flatMap (fun x => spawn (Invariant.key x)) = (xs.map Invariant.key).flatMap spawn
    from (List.flatMap_map ..).symm,keys]
  exact expand unique

def CompleteMap (r : Row) := ((Invariant.items r "roleMap").map Invariant.key).Perm (Invariant.entities r)

theorem names_eq {r t : Row} (same : r.lookup "roster" = t.lookup "roster") :
    Invariant.names r = Invariant.names t := by
  rw [Invariant.names,Invariant.names,Invariant.items,Invariant.items,same]

theorem entities_eq {r t : Row} (same : r.lookup "roster" = t.lookup "roster") :
    Invariant.entities r = Invariant.entities t := by
  rw [Invariant.entities,Invariant.entities,names_eq same]

theorem from_write {s env v} {r : Row} (reset : Bool)
    (run : eval program.library s env (expr (rotation reset)) = .ok v)
    (unique : (Invariant.names r).Nodup)
    (input : s.now.lookup "roster" = r.lookup "roster")
    (output : r.lookup "roleMap" = some v) : CompleteMap r := by
  obtain ⟨ys,rfl,perm⟩ := role_write reset run (by rwa [names_eq input])
  rw [CompleteMap,Invariant.items,output,← entities_eq input]
  exact perm

theorem original {c first} (init : Flow.beginGame program Round.extra c = .ok first) :
    CompleteMap first.now := by
  have unique := (reachable_roster init .initial).unique
  unfold Flow.beginGame at init
  obtain ⟨r,_,init⟩ := ok_bind init
  obtain ⟨vals,writes,init⟩ := ok_bind init
  obtain ⟨out,put,init⟩ := ok_bind init
  cases init
  rw [initialWrites,List.mapM_cons,List.mapM_cons,List.mapM_cons] at writes
  obtain ⟨_,_,rest⟩ := ok_bind writes
  obtain ⟨_,second,done1⟩ := ok_bind rest
  cases done1
  obtain ⟨_,_,next⟩ := ok_bind second
  obtain ⟨_,third,done2⟩ := ok_bind next
  cases done2
  obtain ⟨_,ready,done3⟩ := ok_bind third
  cases done3
  obtain ⟨_,_,ready⟩ := ok_bind ready
  obtain ⟨v,e,d⟩ := ok_bind ready
  cases d
  have keep : allow program.schema 0 "roster" = none := by decide +kernel
  have see : grant program.schema 0 .now "roster" = some (seqT castT) := by decide +kernel
  apply from_write (r:=out.now) (v:=v) false e unique
  · exact (visible_lookup see _).trans ((install_frame put).2.2 "roster" (.inr keep)).symm
  · exact install_present put (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem writers : program.nodes.all (fun n => (n.effect.pre ++ n.effect.patch).all fun w =>
    (w.1 != "roster") && ((w.1 != "roleMap") ||
       ((sameE w.2 (expr (rotation false)) || sameE w.2 (expr (rotation true))) &&
         (grant program.schema n.point .now "roster").isSome))) = true := by decide +kernel

theorem install_map {n : Node} {s t env} {patch : Flow.Patch} {vals}
    (member : n ∈ program.nodes) (part : patch ⊆ n.effect.pre ++ n.effect.patch)
    (run : writesAt program n s env patch = .ok vals)
    (put : install program.schema n.point s vals = .ok t)
    (unique : (Invariant.names s.now).Nodup) (prev : CompleteMap s.now) :
    (Invariant.names t.now).Nodup ∧ CompleteMap t.now := by
  have cert := List.all_eq_true.mp writers _ member
  have eq := writes_names (p := program) (n := n) (s := s) (env := env) run
  have keep : "roster" ∉ vals.map Prod.fst := by
    rw [eq]
    intro h
    obtain ⟨x,m,e⟩ := List.mem_map.mp h
    have test := List.all_eq_true.mp cert _ (part m)
    simp [e] at test
  have same := (install_frame put).2.2 "roster" (.inl keep)
  have keys : (Invariant.names t.now).Nodup := by rwa [names_eq same]
  refine ⟨keys,?_⟩
  by_cases w : "roleMap" ∈ patch.map Prod.fst
  · obtain ⟨⟨a,e⟩,m,head⟩ := List.mem_map.mp w
    change a = "roleMap" at head
    subst a
    have ok := List.all_eq_true.mp cert _ (part m)
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
      Option.isSome_iff_exists] at ok
    obtain ⟨_,yes,⟨_,access⟩⟩ := ok
    obtain ⟨value,code,mem⟩ := written_eval (p := program) (n := n) (s := s) (env := env) run m
    have vis := (visible_lookup access s.now).trans same.symm
    rcases yes with first|reset
    · rw [sameE_eq first] at code
      exact from_write false code keys vis (install_present put mem)
    · rw [sameE_eq reset] at code
      exact from_write true code keys vis (install_present put mem)
  · have kept := (install_frame put).2.2 "roleMap" (.inl (by rw [eq]; exact w))
    rw [CompleteMap,entities_eq same,Invariant.items,kept]
    exact prev

theorem preserved {s : State} {n : Normal} {l u} (member : n.node ∈ program.nodes)
    (run : execute program s n l = .ok u) (unique : (Invariant.names s.now).Nodup)
    (old : CompleteMap s.now) : CompleteMap u.now := by
  unfold execute at run
  obtain ⟨raw,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  unfold executePatch at patch
  obtain ⟨_,pre,patch⟩ := ok_bind patch
  obtain ⟨mid,one,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,post,patch⟩ := ok_bind patch
  obtain ⟨_,two,patch⟩ := ok_bind patch
  cases patch
  have start := install_map (s := snapshot s) (env := raw ++ n.env) member
    (fun _ m => List.mem_append_left _ m) pre one unique old
  exact (install_map (s := mid) (env := raw ++ n.env) member
    (fun _ m => List.mem_append_right _ m) post two start.1 start.2).2

theorem reachable_map {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (path : Reach program first s) : CompleteMap s.now := by
  induction path with
  | initial => exact original init
  | extend reach e ih =>
    obtain ⟨n,norm,_,run⟩ := edge_iff.mp e
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    exact preserved mem run (reachable_roster init reach).unique ih

end RoleMap

theorem reachable_roles {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) :
    Invariant.uniqueKeys (Invariant.items s.now "roleMap") ∧
      ∀ a ∈ Invariant.entities s.now, a ∈ (Invariant.items s.now "roleMap").map Invariant.key := by
  have perm := RoleMap.reachable_map init reachable
  exact ⟨List.Perm.nodup perm.symm (reachable_roster init reachable).nodup,
    fun _ h => List.Perm.mem_iff perm |>.mpr h⟩

end Rule.Ledger
