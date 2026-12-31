import Protagonist.ModuleDisclosure
import Protagonist.ModuleNoticeBase
import Protagonist.ModuleRawOrder
import Protagonist.ModuleEvaluate

namespace Joint.ModuleSupport.Disclosure
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Space.Cost Rule.Deal.Evidence Origin Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000


def pack (m : Message) : V := .pair (.many .seq Deal.seatT (m.audience.map (.key "席")))
  (.pair (.key "文本" m.kind) (words m.args))

theorem exact_words {v xs} (h : Machine.keys "文本" v = .ok xs) : v = words xs := by
  unfold Machine.keys at h
  split at h
  · rename_i k vs
    by_cases same : "文本" = k
    · subst k
      rw [Notice.decode_words (xs:=vs) (ys:=xs) h];rfl
    · simp [same,Bind.bind,Except.bind,MonadExceptOf.throw,Except.error] at h
  · contradiction

theorem exact_pack {xs t ms} (read : messages (.many .seq t xs) = .ok ms) :
    xs = ms.map pack := by
  induction xs generalizing ms with
  | nil => cases read;rfl
  | cons x xs ih =>
    rw [messages,List.mapM_cons] at read
    obtain ⟨_,one,rest⟩ := ok_bind read
    obtain ⟨_,more,z⟩ := ok_bind rest
    cases z
    split at one <;> try contradiction
    obtain ⟨_,a,h⟩ := ok_bind one
    obtain ⟨_,b,e⟩ := ok_bind h
    cases e
    rw [Progress.seats_exact a,exact_words b,ih more];rfl

def board (ns : List String) : Message := ⟨who,"盘面",ns⟩
def reveal (args : List String) : Message := ⟨who,"揭示",args⟩
def choice (ts : List String) : Message := ⟨["0","1","2"],"跟随",ts⟩
def merged : Message := ⟨who,"同时",["盘面","揭示"]⟩

def kept := keep "公开结果" (v "发布列") Deal.msgT
  (both ((v "公开结果").first.eq Deal.seats)
    ((klist "文本" History.resultKinds).has (v "公开结果").second.first))

theorem selected {lib snap env t ns args xs}
    (raw : eval lib snap env (v "发布列") = .ok (.many .seq t (xs.map pack)))
    (shape : xs = [board ns,reveal args] ∨ ∃ ts, xs = [board ns,choice ts,reveal args]) :
    eval lib snap env kept = .ok (.many .seq Deal.msgT ([board ns,reveal args].map pack)) := by
  rw [kept,keep,flat,eval.eq_8,raw]
  rcases shape with rfl|⟨ts,rfl⟩ <;>
    simp +decide only [E.empty,E.one,E.first,E.second,E.pair,E.cat,E.key,E.has,E.eq,E.b,Deal.seats,
    eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,eval.eq_8,acc,v,txt,klist,both,
    List.lookup_cons,beq_self_eq_true,List.map_cons,List.map_nil,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,need,Binary.apply,Unary.apply,V.pack,arrange,pack,board,choice,reveal,History.resultKinds,who,
    show ("累计." ++ "公开结果" == "公开结果") = false by decide,Constants.seats,Deal.seatT,
    List.contains_iff_mem,beq_iff_eq,V.many.injEq,List.cons.injEq,V.key.injEq,List.mem_cons,
    if_true,if_false,↓reduceIte,List.append_nil,List.nil_append] <;> rfl

theorem count_two (cmp : V → V → Bool) (ns args) :
    (arrange .set cmp ([board ns,reveal args].map pack)).length = 2 := by
  let xs := [board ns,reveal args].map pack
  have distinct : xs.Nodup := by simp +decide [xs,pack,board,reveal]
  have eq : (arrange .set cmp xs).Perm xs := by
    apply List.perm_iff_count.mpr
    intro a
    rw [set_count,set_count' xs distinct]
  exact eq.length_eq

theorem size_eval (lib snap env ns args) :
    eval lib snap (("本批结果",.many .seq Deal.msgT ([board ns,reveal args].map pack))::env)
      (lt (.n 1) (Casting.unique (v "本批结果")).size) = .ok (.b true) := by
  have seq (cmp : V → V → Bool) (xs : List V) : arrange .seq cmp xs = xs := rfl
  simp only [lt,E.n,E.size,Casting.unique,v,eval.eq_1,eval.eq_5,eval.eq_4,eval.eq_2,
    List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Unary.apply,V.pack,seq,count_two]
  rfl

theorem flag_two {lib snap env t ns args xs f ms}
    (raw : eval lib snap env (v "发布列") = .ok (.many .seq t (xs.map pack)))
    (shape : xs = [board ns,reveal args] ∨ ∃ ts, xs = [board ns,choice ts,reveal args])
    (flag : eval lib snap env (History.simultaneous (v "发布列")) = .ok f)
    (read : messages f = .ok ms) : ms = [merged] := by
  have picked := selected raw shape
  unfold kept at picked
  rw [History.simultaneous,eval.eq_7,picked] at flag
  simp only [Bind.bind,Except.bind] at flag
  rw [Death.eval_cond (size_eval lib snap env ns args),if_pos rfl] at flag
  have kinds : ∀ env', eval lib snap
      (("本批结果",.many .seq Deal.msgT ([board ns,reveal args].map pack))::env')
      (collect "组员" (v "本批结果") Casting.textT (v "组员").second.first) =
      .ok (words ["盘面","揭示"]) := by
    intro env'
    apply Real.collect_eval (encode:=pack) (xs:=[board ns,reveal args])
      (out:=fun m => .key "文本" m.kind) (u:=Deal.msgT)
    · rw [v,eval.eq_2];rfl
    intro m _ _
    rw [E.first,E.second,eval.eq_4,eval.eq_4,v,eval.eq_2]
    rfl
  simp only [Deal.msg,Deal.seats,E.one,E.pair,txt,E.key,eval.eq_4,eval.eq_5,eval.eq_1,
    kinds,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at flag
  cases flag;cases read;rfl

end Joint.ModuleSupport.Disclosure
