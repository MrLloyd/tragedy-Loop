import Protagonist.ModuleDeltaKeys

/-! 将实际 F4 差分按原键序写成文本。旧值与新值一致时不写；
    新盘查无此格时沿正式表达使用“撤下”。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Casting Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def changed := E.cond ((column "旧").eq (column "新")) (.empty .seq Casting.textT)
  ((v "格").cat ((Deal.fields [txt "="]).cat ((column "新").cat (Deal.fields [txt ";"]))))
def changes := flat "格" rowKeys Casting.textT changed
def report (ys : Grid) (key : Coord) := key ++ ["="] ++ value ys key
def line (xs ys : Grid) (key : Coord) :=
  if value xs key = value ys key then [] else report ys key ++ [";"]
def stream (xs ys : Grid) (ks : List Coord) := ks.flatMap (line xs ys)

theorem word_cat {lib s env x y a b}
    (left : eval lib s env x = .ok (words a)) (right : eval lib s env y = .ok (words b)) :
    eval lib s env (x.cat y) = .ok (words (a ++ b)) := by
  rw [E.cat,Death.eval_at_bin _ left right]
  simp only [words,Binary.apply,V.pack,arrange,List.map_append]

theorem word_one (lib : Library) (s : Snapshot) (env : Row) (k : String) :
    eval lib s env (Deal.fields [txt k]) = .ok (words [k]) := by
  simp [Deal.fields,txt,E.key,E.cat,E.one,E.empty,eval,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange,words]
  rfl

theorem change_eval (lib : Library) (s : Snapshot) (xs ys : Grid) (key : Coord) (prev : V) :
    eval lib s (one xs ys key prev) changed = .ok (words (line xs ys key)) := by
  let r := one xs ys key prev
  have get (k : String) (zs : Grid) (eq : r.lookup k = some (table zs)) :
      eval lib s r (column k) = .ok (words (value zs key)) := by
    apply lookup
    change eval lib s r (v k) = _
    rw [v,eval.eq_2,eq]
    rfl
  have old := get "旧" xs rfl
  have now := get "新" ys rfl
  have same : eval lib s r ((column "旧").eq (column "新")) =
      .ok (.b (words (value xs key) == words (value ys key))) := Death.eval_at_bin _ old now
  have k : eval lib s r (v "格") = .ok (words key) := by rw [v,eval.eq_2];rfl
  rw [changed,Death.eval_cond same,line]
  simp only [beq_iff_eq]
  by_cases eq : value xs key = value ys key
  · rw [if_pos (congrArg words eq),if_pos eq,E.empty,eval.eq_1];rfl
  · rw [if_neg (fun h => eq (words_inj h)),if_neg eq]
    simpa only [report,List.append_assoc] using word_cat k
      (word_cat (word_one lib s r "=") (word_cat now (word_one lib s r ";")))

def add (lib : Library) (s : Snapshot) (xs ys : Grid) (r a : V) :=
  eval lib s (("格",a)::("累计.格",r)::bothRows xs ys) ((acc "格").cat changed)

theorem fold_rows (lib : Library) (s : Snapshot) (xs ys : Grid) (ks : List Coord) (old : Coord) :
    (ks.map words).foldlM (add lib s xs ys) (words old) = .ok (words (old ++ stream xs ys ks)) := by
  induction ks generalizing old with
  | nil => simp [stream];rfl
  | cons k ks ih =>
    have before : eval lib s (one xs ys k (words old)) (acc "格") = .ok (words old) := by
      rw [acc,v,eval.eq_2]
      rfl
    have step : add lib s xs ys (words old) (words k) = .ok (words (old ++ line xs ys k)) :=
      word_cat before (change_eval _ _ _ _ _ _)
    rw [List.map_cons,List.foldlM_cons,step]
    have tail := ih (old ++ line xs ys k)
    rw [List.append_assoc] at tail
    exact tail

theorem all_rows (lib : Library) (s : Snapshot) (xs ys : Grid) :
    ∃ ks : List Coord,
      eval lib s (bothRows xs ys) changes = .ok (words (stream xs ys ks)) ∧
      ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst := by
  obtain ⟨ks,read,keys⟩ := keys_of lib s xs ys
  refine ⟨ks,?_,keys⟩
  rw [changes,flat,eval.eq_8,read,E.empty,eval.eq_1]
  exact fold_rows lib s xs ys ks []

def send := E.cond (Casting.empty (v "改动")) (.empty .seq Deal.msgT)
  (.one .seq (Deal.msg Deal.seats "盘面" (v "改动")))
def who := ["J","0","1","2"]
def delivered (xs : Coord) : List Message :=
  if xs = [] then [] else [⟨who,"盘面",xs⟩]

theorem text_args (xs : Coord) : Machine.keys "文本" (words xs) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Machine.keys,words,Casting.textT,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.map_cons,Bind.bind,Except.bind,Pure.pure,Except.pure] at ih ⊢
    rw [List.mapM_cons,ih]
    rfl

theorem sent {lib s env d ms xs} (r : eval lib s (("改动",words xs)::env) send = .ok d)
    (dec : messages d = .ok ms) : ms = delivered xs := by
  have changed : eval lib s (("改动",words xs)::env) (v "改动") = .ok (words xs) := by
    rw [v,eval.eq_2];rfl
  have test : eval lib s (("改动",words xs)::env) (Casting.empty (v "改动")) =
      .ok (.b (V.n xs.length == V.n 0)) := by
    rw [Casting.empty,E.eq,E.size,E.n,eval.eq_5,eval.eq_4,eval.eq_1,changed]
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,words,Unary.apply,List.length_map,Binary.apply]
  simp only [send,Death.eval_cond test,beq_iff_eq,V.n.injEq,List.length_eq_zero_iff] at r
  by_cases eq : xs = []
  · rw [if_pos eq,E.empty,eval.eq_1] at r
    cases r;cases dec
    simp [delivered,eq]
  rw [if_neg eq] at r
  simp only [E.one,Deal.msg,Deal.seats,E.pair,txt,E.key,eval.eq_4,eval.eq_5,
    eval.eq_1,changed,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at r
  cases r
  simp only [messages,List.mapM_cons,List.mapM_nil,text_args] at dec
  cases dec
  rw [delivered,if_neg eq]
  rfl

end Joint.ModuleSupport.Delta
