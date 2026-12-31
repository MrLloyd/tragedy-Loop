import Protagonist.CastFSTable

/-! 核内规约只用正式求值方程。集合按序列化排序，证明仅用排序的置换性质。 -/
namespace Joint.CastStage.FSTable
open Rule SlotValid
open Rule.Casting hiding card
set_option maxRecDepth 18000
set_option maxHeartbeats 850000

def keyEq (x y : V) : Bool :=
  match x,y with
  | .key a b,.key c d => a == c && b == d
  | .pair (.key a b) (.null r),.pair (.key c d) (.null t) => a == c && b == d && r == t
  | _,_ => x == y

theorem keyEq_same (x y) : keyEq x y = (x == y) := by
  unfold keyEq
  split <;> apply Bool.eq_iff_iff.mpr <;> simp

theorem compare_key (x y) : Binary.eq.apply x y = .ok (.b (keyEq x y)) := by
  rw [keyEq_same];rfl

def member (x : V) (xs : List V) := xs.any (keyEq x)

theorem member_same (x xs) : member x xs = xs.contains x := by
  simp only [member,List.contains_eq_any_beq,show keyEq x = fun y => x == y by
    funext y; exact keyEq_same ..]

theorem test_member (x y) : Binary.member.apply x y =
    match x with
    | .many _ _ xs => .ok (.b (member y xs))
    | _ => .error "二元类型" := by
  cases x <;> simp [member_same,Binary.apply]

def distinctKeys : List V → List V
  | [] => []
  | x :: xs => x :: (distinctKeys xs).filter (fun y => !(keyEq y x))

theorem distinct_eq (xs) : distinctKeys xs = Space.uniq xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [distinctKeys,ih,keyEq_same,Space.uniq]; rfl

theorem count_unique {xs : List V} (unique : xs.Nodup) {x : V} (m : x ∈ xs) :
    xs.count x = 1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp m with rfl|tail
    · simp [List.count_cons,List.count_eq_zero.mpr fresh]
    · have ne : a ≠ x := by rintro rfl; contradiction
      simp [List.count_cons,ne,ih sub tail]

theorem distinct_sorted (xs : List V) (cmp) :
    (Space.uniq (xs.mergeSort cmp)).Perm (distinctKeys xs) := by
  rw [distinct_eq,List.perm_iff_count]
  intro x
  have iff : x ∈ Space.uniq (xs.mergeSort cmp) ↔ x ∈ Space.uniq xs := by
    simp only [Space.mem_uniq,(List.mergeSort_perm xs cmp).mem_iff]
  by_cases m : x ∈ Space.uniq xs
  · rw [count_unique (Space.nodup_uniq _) (iff.mpr m),count_unique (Space.nodup_uniq _) m]
  · rw [List.count_eq_zero.mpr (mt iff.mp m),List.count_eq_zero.mpr m]

def frontList := collect "条" contrib faceT (v "条").first

def body : E :=
  match slotExpr with
  | .bin _ _ (.fold _ _ _ _ (.bin _ _ term)) => term
  | _ => .b false

def extra : E :=
  match slotExpr with
  | .bin _ term _ => term
  | _ => .b false

theorem split_slot :
    slotExpr = extra.cat (flat "面" (Casting.unique frontList) slotT body) := rfl

def values : V → List V
  | .many _ _ xs => xs
  | _ => []

def content (r : Result V) := (r.toOption.map values).getD []

def chunk (snap : Snapshot) (x : V) :=
  content (eval (deps.drop 4) snap (("面",x)::unitRow) body)

def foldBody (snap : Snapshot) (old x : V) := eval (deps.drop 4) snap
  (("面",x)::("累计.面",old)::unitRow) ((acc "面").cat body)

theorem independent (s : Snapshot) (x old) :
    eval (deps.drop 4) s (("面",x)::("累计.面",old)::unitRow) body =
      eval (deps.drop 4) s (("面",x)::unitRow) body :=
  SameBatch.omission _ _ "累计.面" old unitRow body (by decide +kernel) [("面",x)]

theorem one_chunk {s vs x w} (run : foldBody s (.many .seq slotT vs) x = .ok w) :
    w = .many .seq slotT (vs ++ chunk s x) := by
  rw [foldBody,E.cat,eval.eq_5,independent] at run
  obtain ⟨_,first,rest⟩ := SlotBridge.bindOK.mp run
  simp [acc,v,eval,need,List.lookup_cons] at first
  cases first
  obtain ⟨t,read,eq⟩ := SlotBridge.bindOK.mp rest
  rw [chunk,read]
  cases t <;> try contradiction
  exact (Except.ok.inj eq).symm

theorem all_chunks {s vs xs w} (run : List.foldlM (foldBody s) (.many .seq slotT vs) xs = .ok w) :
    w = .many .seq slotT (vs ++ xs.flatMap (chunk s)) := by
  induction xs generalizing vs with
  | nil => simpa [Pure.pure,Except.pure,eq_comm] using run
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,first,rest⟩ := SlotBridge.bindOK.mp run
    rw [one_chunk first] at rest
    simpa using ih rest
def stockAt (s : Snapshot) :=
  content (eval (deps.drop 4) s unitRow extra) ++
    (distinctKeys (content (eval (deps.drop 4) s unitRow frontList))).flatMap (chunk s)

theorem projected {s w} (run : eval (deps.drop 4) s unitRow slotExpr = .ok w) :
    (values w).Perm (stockAt s) := by
  rw [split_slot,E.cat,eval.eq_5] at run
  obtain ⟨a,ex,rest⟩ := SlotBridge.bindOK.mp run
  obtain ⟨b,rows,eq⟩ := SlotBridge.bindOK.mp rest
  rw [flat,eval.eq_8,Casting.unique,eval.eq_4,eval.eq_4] at rows
  obtain ⟨_,left,rows⟩ := SlotBridge.bindOK.mp rows
  obtain ⟨_,inside,cast⟩ := SlotBridge.bindOK.mp left
  obtain ⟨v,src,packed⟩ := SlotBridge.bindOK.mp inside
  rw [stockAt,src,ex]
  cases v <;> try contradiction
  cases packed
  cases cast
  obtain ⟨_,start,run⟩ := SlotBridge.bindOK.mp rows
  rw [E.empty,eval.eq_1] at start
  cases start
  have final := all_chunks (s := s) (vs := []) run
  subst b
  have sequence : ∃ t xs, a = .many .seq t xs := by
    rcases Rule.Progress.or_cond ex with ⟨_,yes⟩|⟨_,no⟩
    · rw [E.one,eval.eq_4] at yes
      obtain ⟨_,_,hit⟩ := SlotBridge.bindOK.mp yes
      cases hit
      exact ⟨_,_,rfl⟩
    · rw [E.empty,eval.eq_1] at no
      cases no
      exact ⟨_,_,rfl⟩
  obtain ⟨_,_,rfl⟩ := sequence
  cases eq
  exact List.Perm.append_left _ (List.Perm.flatMap_right (chunk s) (distinct_sorted _ _))

def decode (v : V) := (Make.slot v).toOption.getD SlotRelation.civilian

theorem slotList {xs ys} (eq : List.mapM Make.slot xs = .ok ys) : xs.map decode = ys := by
  induction xs generalizing ys with
  | nil => cases eq; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at eq
    obtain ⟨r,first,rest⟩ := SlotBridge.bindOK.mp eq
    obtain ⟨slots,more,fin⟩ := SlotBridge.bindOK.mp rest
    cases fin
    rw [List.map_cons,ih more,decode,first]
    rfl

def asTable (p : Structure) (slots given : List V) :=
  {p with slots := slots.map decode, outsiders := (Make.identities "FS").filter fun r =>
    !(member (.key "身份" r) given) && !("FS" == "BTX+" && r == "因果残片")}

def reduced (p : Structure) :=
  let s := view (Make.fieldRow "FS" p)
  testTable (asTable p (stockAt s) (content (eval (deps.drop 5) s unitRow suppliedExpr)))

theorem perm_table (p : Structure) {xs ys : List V} (given : List V) (order : xs.Perm ys) :
    testTable (asTable p xs given) = testTable (asTable p ys given) := by
  have slots := order.map decode
  have all (test : Slot → Bool) : (xs.map decode).all test = (ys.map decode).all test := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,slots.mem_iff]
  simp only [testTable,asTable,fsStructure,fsFronts,(slots.map Slot.front).count_eq,all]

theorem reduction {p q} (loaded : Make.loadSlots "FS" p = .ok q) :
    testTable q = reduced p := by
  obtain ⟨xs,x,rest⟩ := SlotBridge.bindOK.mp (from_query loaded)
  obtain ⟨ys,y,done⟩ := SlotBridge.bindOK.mp rest
  have perm := projected x
  unfold reduced
  dsimp only
  rw [y,← perm_table _ _ perm]
  unfold writeSlots at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  obtain ⟨_,raw,e⟩ := SlotBridge.bindOK.mp done
  cases e
  simp only [asTable,content,values,Except.toOption,Option.map_some,Option.getD_some,slotList raw,member_same]
  rfl

end Joint.CastStage.FSTable
