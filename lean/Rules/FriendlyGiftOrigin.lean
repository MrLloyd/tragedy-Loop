import Rules.FriendlyReviewThree
import Rules.ProgressLeg

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 7000
set_option maxHeartbeats 850000

theorem unpack {lib s env name src t body out x}
    (run : eval lib s env (flat name src t body) = .ok out) (has : Has x out) :
    ∃ value prev next input, eval lib s env src = .ok input ∧ Has value input ∧
      eval lib s ((name,value)::("累计." ++ name,prev)::env) body = .ok next ∧ Has x next := by
  obtain ⟨a,xs,ys,fromSource,eq,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,same,hit⟩ := has
  cases eq
  cases same
  obtain ⟨u,m,vs,⟨prev,k,ty,e⟩,found⟩ := back x hit
  exact ⟨u,prev,_,_,fromSource,⟨_,_,_,rfl,m⟩,e,_,_,_,rfl,found⟩

theorem yes_branch {lib s env g body ty out x}
    (run : eval lib s env (.cond g body (.empty .seq ty)) = .ok out)
    (has : Has x out) :
    eval lib s env g = .ok (.b true) ∧ eval lib s env body = .ok out := by
  rw [eval.eq_6] at run
  obtain ⟨_,test,run⟩ := ok_bind run
  split at run <;> try contradiction
  split at run
  · rename_i e
    rw [e] at test
    exact ⟨test,run⟩
  · rw [E.empty,eval.eq_1] at run
    cases run
    obtain ⟨_,_,_,same,h⟩ := has
    cases same
    contradiction

theorem one_value {lib s env term out x}
    (run : eval lib s env (Flow.grantOne term) = .ok out) (has : Has x out) :
    eval lib s env term = .ok x := by
  rw [Flow.grantOne,E.one,eval.eq_4] at run
  obtain ⟨v,e,made⟩ := ok_bind run
  cases made
  obtain ⟨_,_,_,eq,h⟩ := has
  cases eq
  rw [List.mem_singleton.mp h]
  exact e

theorem joined {lib s env l r x}
    (run : eval lib s env (E.pair l r) = .ok x) :
    ∃ a b, x = .pair a b ∧ eval lib s env l = .ok a ∧ eval lib s env r = .ok b := by
  rw [E.pair,eval.eq_5] at run
  obtain ⟨a,left,h⟩ := ok_bind run
  obtain ⟨b,right,e⟩ := ok_bind h
  cases e
  exact ⟨a,b,rfl,left,right⟩

def actorVar := v "发动卡"
def idxVar := inc (v "能力下标")
def keyVar := actorVar.pair idxVar
def userVar := v "使用者及内调"
def grantRule := both (usable userVar.first keyVar (v "本项").second)
    (.cond (present userVar.second) (userVar.second.eq (.un .just keyVar))
      (authorized userVar.first keyVar (v "本项").first))

def valTerm := keyVar.pair ((v "视作区域").pair ((v "后段值").pair (v "实参列")))
def keyAt (a : V) (i : Nat) := a.pair (.n (i+1))

structure Origin (lib : Library) (s : Snapshot) (q l u : V) where
  a : V
  i : Nat
  z : V
  later : V
  params : V
  facts : Row
  renderEnv : Row
  paramEnv : Row
  input : V
  value : u = (keyAt a i).pair (z.pair (later.pair params))
  render : eval lib s renderEnv (renderUse valTerm) = .ok l
  info : eval lib s renderEnv valTerm = .ok u
  request : eval lib s facts userVar = .ok q
  current : eval lib s facts keyVar = .ok (keyAt a i)
  permitted : eval lib s facts grantRule = .ok (.b true)
  offered : eval lib s paramEnv (.call "G7.参数" (userVar.first.pair (keyVar.pair (v "视作区域")))) = .ok input
  mem : Has params input
  user : eval lib s paramEnv userVar = .ok q
  key : eval lib s paramEnv keyVar = .ok (keyAt a i)
  area : eval lib s paramEnv (v "视作区域") = .ok z

theorem indexed {lib s env e out x}
    (run : eval lib s env (.un .range e) = .ok out) (has : Has x out) : ∃ i, x = .n i := by
  rw [eval.eq_4] at run
  obtain ⟨v,_,apply⟩ := ok_bind run
  cases v <;> try contradiction
  cases apply
  obtain ⟨_,_,_,eq,h⟩ := has
  cases eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl⟩

theorem from_offer {lib s q out l u}
    (run : eval lib s [("使用者及内调",q)] offered = .ok out) (has : Has (.pair l u) out) :
    Nonempty (Origin lib s q l u) := by
  unfold offered at run
  obtain ⟨a,p1,r1,_,_,_,e1,m1⟩ := unpack run has
  rw [eval.eq_7] at e1
  obtain ⟨gifts,_,e1⟩ := ok_bind e1
  obtain ⟨ix,p2,r2,_,idx,valid,e2,m2⟩ := unpack e1 m1
  obtain ⟨i,rfl⟩ := indexed idx valid
  rw [eval.eq_7] at e2
  obtain ⟨gift,_,e2⟩ := ok_bind e2
  obtain ⟨grant,next⟩ := yes_branch e2 m2
  obtain ⟨z,p3,r3,_,_,_,e3,m3⟩ := unpack next m2
  obtain ⟨params,p4,r4,input,call,inRows,e4,m4⟩ := unpack e3 m3
  rw [collect] at e4
  obtain ⟨later,p5,r5,_,_,_,e5,m5⟩ := unpack e4 m4
  obtain ⟨label,data,eq,render,info⟩ := joined (one_value e5 m5)
  cases eq
  refine ⟨⟨a,i,z,later,params,_,_,_,input,?_,render,info,?_,?_,grant,call,inRows,?_,?_,?_⟩⟩
  · simp [v,E.pair,inc,E.n,eval.eq_1,eval.eq_2,eval.eq_5,need,List.lookup_cons,Bind.bind,
      Except.bind,Pure.pure,Except.pure,Binary.apply] at info
    exact info.symm
  all_goals
    simp [keyVar,idxVar,actorVar,userVar,v,E.pair,inc,E.n,keyAt,eval.eq_1,eval.eq_2,eval.eq_5,
      need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]

theorem delegation {lib s p key l u}
    (o : Origin lib s (.pair p (.just key)) l u) : key = keyAt o.a o.i := by
  have permission := o.permitted
  unfold grantRule at permission
  have check := (and_yes permission).2
  simp only [E.second,E.eq,present,eval.eq_6,eval.eq_4,eval.eq_5,o.request,o.current,
    Bind.bind,Except.bind,Unary.apply,Binary.apply,if_true,Except.ok.injEq,V.b.injEq,
    beq_iff_eq,V.just.injEq] at check
  exact check

theorem any_witness {lib s env name src test}
    (yes : eval lib s env (anyOf name src test) = .ok (.b true)) :
    ∃ a z value, eval lib s env src = .ok value ∧ Has a value ∧
      eval lib s ((name,a)::("累计." ++ name,z)::env) test = .ok (.b true) := by
  rw [anyOf,eval.eq_8] at yes
  obtain ⟨_,input,ys⟩ := ok_bind yes
  split at ys <;> try contradiction
  rw [E.b,eval.eq_1] at ys
  let found := ∃ a z value, eval lib s env src = .ok value ∧ Has a value ∧
      eval lib s ((name,a)::("累计." ++ name,z)::env) test = .ok (.b true)
  refine Agree.accumulates (fun b => b = .b true → found) (by intro h; cases h) ys ?_ rfl
  intro u x y seen ih e h
  subst y
  rw [either,eval.eq_6] at e
  obtain ⟨_,b,r⟩ := ok_bind e
  split at r <;> try contradiction
  split at r
  · rename_i which
    have ne : ("累计." ++ name == name) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have z := congrArg String.length (beq_iff_eq.mp eq)
      simp at z
      exact (by decide : "累计.".length ≠ 0) z
    simp only [acc,v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need,Except.ok.injEq,which] at b
    exact ih b
  · exact ⟨x,u,_,input,⟨_,_,_,rfl,seen⟩,r⟩

def adultTag : V → Bool
  | .key t a => t == "属性" && a == "成人"
  | _ => false

def isAdult : V → Bool
  | .pair a (.pair _ (.pair _ (.pair (.many _ _ xs) _))) =>
    !xs.any adultTag || (match a with | .key n k => n == "卡" && k != "妹妹" | _ => false)
  | _ => false

def characters := match Constants.characters with | .many _ _ xs => xs | _ => []
theorem adultChecked : characters.all isAdult = true := by decide +kernel

theorem adult {lib s env a} (ok : eval lib s (("成人",a)::env) (charAttr (v "成人") "成人") =
    .ok (.b true)) : ∃ k, a = .key "卡" k ∧ k ≠ "妹妹" := by
  obtain ⟨row,prior,value,src,h,test⟩ := any_witness ok
  rw [eval.eq_1] at src
  cases src
  have seen : row ∈ characters := by
    obtain ⟨_,_,_,eq,here⟩ := h
    unfold characters
    rw [eq]
    exact here
  have approved := List.all_eq_true.mp adultChecked _ seen
  obtain ⟨equal,present⟩ := and_yes test
  unfold isAdult at approved
  split at approved
  · rename_i a' q t k ty xs endRow
    simp [E.eq,E.first,v,eval.eq_2,eval.eq_4,eval.eq_5,need,List.lookup_cons,
      Unary.apply,Binary.apply,Bind.bind,Except.bind] at equal
    simp [E.has,E.first,E.second,E.key,charAttrs,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
      need,List.lookup_cons,Pure.pure,Except.pure,Unary.apply,Binary.apply,Bind.bind,Except.bind] at present
    have yes : xs.any adultTag := List.any_eq_true.mpr ⟨_,present,rfl⟩
    rw [yes] at approved
    simp only [Bool.not_true,Bool.false_or] at approved
    split at approved
    · rename_i sort name
      simp at approved
      exact ⟨name,by rw [← equal,approved.1],approved.2⟩
    · cases approved
  · cases approved

def otherArgs (params : V) := params ≠ .many .seq Casting.textT [] ∧
  ∃ name rest, name ≠ "妹妹" ∧ params = .many .seq Casting.textT (.key "文本" name :: rest)

theorem adults {lib s env owner xs out params}
    (run : eval lib s env (otherAdults owner xs) = .ok out) (has : Has params out) :
    otherArgs params := by
  unfold otherAdults at run
  obtain ⟨a,p,r,_,_,_,gate,m⟩ := unpack run has
  obtain ⟨tested,more⟩ := yes_branch gate m
  obtain ⟨name,rfl,ne⟩ := adult tested
  rw [eval.eq_7] at more
  obtain ⟨_,_,more⟩ := ok_bind more
  obtain ⟨_,_,_,_,ran,indexedRow,cond,m⟩ := unpack more m
  obtain ⟨i,rfl⟩ := indexed ran indexedRow
  obtain ⟨_,next⟩ := yes_branch cond m
  have final := one_value next m
  simp only [fields,List.foldr_cons,List.foldr_nil,text,v,inc,E.n,E.key,E.one,E.empty,E.cat,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
    need,List.lookup_cons,Pure.pure,Except.pure,Bind.bind,Except.bind] at final
  change Except.ok (V.many .seq Casting.textT [.key "文本" name,.key "文本" (toString (i+1))]) = Except.ok params at final
  cases final
  exact ⟨by simp,name,_,ne,rfl⟩

end Rule.Friendly.Evidence.Gift
