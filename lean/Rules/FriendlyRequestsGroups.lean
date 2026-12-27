import Rules.FriendlyRequestsReborn

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


abbrev Key := String × Nat
def holder (k : Key) := V.pair (.key "卡" k.1) (.n k.2)
def recipients : List Key := [("转校生",1),("教主",1),("大小姐",1),("偶像",2),("UP主",1),
   ("临时工？",1),("媒体人",1),("医生",1),("教师",1),("军人",1),("刑警",2)]
def data (names : List String) := V.many .seq Casting.textT (names.map word)
def CardAt (es : List V) (name : String) := V.key "卡" name ∈ es
def First (es : List V) (ps : V) := ∃ a suffix, CardAt es a ∧
  ps = .many .seq Casting.textT (word a :: suffix)
def News (es : List V) (ps : V) := ∃ a, (CardAt es a ∨ a ∈ boardNames) ∧ ps = data [a]
def Power (es : List V) (ps : V) := ∃ a k, CardAt es a ∧ k ∈ ["希","绝"] ∧ ps = data [a,k]
def Appraised (es : List V) (xs : List Count) (ps : V) :=
  ∃ a b k, CardAt es a ∧ CardAt es b ∧ (k = "" ∨ (k ∈ kinds ∧ 0 < measure (a,k) xs)) ∧ ps = data [a,b,k]
def Legal (es : List V) (xs : List Count) (k : Key) (ps : V) :=
  (k ∈ recipients → First es ps) ∧
  (k = ("媒体人",2) → News es ps) ∧
  (k = ("上位存在",1) → Power es ps) ∧
  (k = ("鉴别员",1) → Appraised es xs ps)

theorem matches_key {lib s env e k}
    (known : eval lib s env e = .ok (holder k)) (rows : List Key) :
    eval lib s env (matchesGift e rows) = .ok (.b (rows.contains k)) := by
  induction rows with
  | nil =>
    rw [matchesGift,List.map_nil,someOf,List.foldr_nil,E.b,eval.eq_1];rfl
  | cons a rows ih =>
    obtain ⟨name,i⟩ := a
    have hit : eval lib s env (hasKey e name i) = .ok (.b (k == (name,i))) := by
      simp only [hasKey,byKey,E.eq,E.pair,card,E.key,E.n,eval.eq_1,eval.eq_5,known,Bind.bind,
        Except.bind,Pure.pure,Except.pure,Binary.apply,holder]
      apply congrArg
      apply congrArg
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,V.pair.injEq,V.key.injEq,V.n.injEq,true_and,Prod.ext_iff]
    change eval lib s env (.cond (hasKey e name i) (.b true) (matchesGift e rows)) = _
    rw [Death.eval_cond hit,List.contains_cons]
    by_cases h : k = (name,i)
    · rw [if_pos (by simp [h]),E.b,eval.eq_1];simp [h];rfl
    · rw [if_neg (by simp [h]),ih]
      simp [h]

def bodyFor (k : Key) (groups : List (List Key × E) := parameterGroups) :=
  groups.foldr (fun (ks,vs) l => if ks.contains k then vs else l) noneRows

theorem pick_body {lib s env k} (known : eval lib s env holderKey = .ok (holder k))
    (groups : List (List Key × E)) :
    eval lib s env (expand groups) = eval lib s env (bodyFor k groups) := by
  induction groups with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨keys,body⟩ := pair
    change eval lib s env (.cond (matchesGift holderKey keys) body (expand rest)) =
      eval lib s env (if keys.contains k then body else bodyFor k rest)
    rw [Death.eval_cond (matches_key known keys)]
    split
    · rfl
    · exact ih

def media := singletonArgs ((Finale.texts "同区文本" neighbors).cat
  (.cond (boards.has origin) (fields [text origin]) args0))
def wealthy := E.cond ((klist "区域" ["学校","都市"]).has origin) (singletonArgs neighbors) noneRows
def higher := pairedArgs neighbors (klist "文本" ["希","绝"])
def primary := [singletonArgs others,singletonArgs exceptActor,singletonArgs neighbors,
  singletonArgs (high exceptActor),wealthy,pairedArgs others modes,pairedArgs (students neighbors) modes]

theorem ordinary_table : recipients.all fun k => primary.any (sameE (bodyFor k)) := by decide +kernel

theorem ordinary_body {k} (h : k ∈ recipients) : bodyFor k ∈ primary := by
  obtain ⟨src,mem,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp ordinary_table _ h)
  rw [sameE_eq same];exact mem

theorem special_table :
    bodyFor ("媒体人",2) = media ∧ bodyFor ("上位存在",1) = higher ∧
    bodyFor ("鉴别员",1) = appraisal others := ⟨rfl,rfl,rfl⟩

end Rule.Ledger.Friend
