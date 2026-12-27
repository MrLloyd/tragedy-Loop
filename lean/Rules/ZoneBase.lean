import Rules.DealSafetyReach
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine

def ident (p k : String) (n : Nat) : V := .pair (.key "席" p) (.pair (.key "牌" k) (.n n))
def ownerSide (p : String) := if p = "J" then "J" else "H"
def bonus (k : String) : Bool := k == "希望+1" || k == "绝望+1"
def granted (p : String) := if p = "J" then "绝望+1" else "希望+1"
def issuedRow (side k : String) (n : Nat) (limited : Bool) (group : String) : V :=
  .pair (.key "阵营" side) (.pair (.key "牌" k) (.pair (.n n) (.pair (.b limited) (.key "牌组" group))))
def tagged : V → Bool
  | .pair (.key "阵营" _) (.pair (.key "牌" _) (.pair (.n _) (.pair (.b _) (.key "牌组" _)))) => true
  | _ => false

theorem data_row {x} (mem : x ∈ actionRows) :
    ∃ side k n b g, x = issuedRow side k n b g := by
  have good : actionRows.all tagged = true := by decide +kernel
  have tag := List.all_eq_true.mp good _ mem
  unfold tagged at tag
  split at tag
  · exact ⟨_,_,_,_,_,rfl⟩
  contradiction

def basePart (p : String) (ahr : Bool) : V → List V
  | .pair (.key _ u) (.pair (.key _ k) (.pair (.n n) (.pair _ (.key _ g)))) =>
    if u = ownerSide p ∧ (g = "基础" ∨ (ahr = true ∧ g = "AHR")) then
      (List.range n).map fun i => ident p k (i+1)
    else []
  | _ => []

def bases (p : String) (ahr : Bool) := actionRows.flatMap (basePart p ahr)
def inHands (id : V) := V.pair id handValue
def starts (p : String) (ahr : Bool) := (bases p ahr).map inHands

def faceNumber : V → String × Nat
  | .pair _ (.pair (.key _ k) (.n n)) => (k,n)
  | _ => ("",0)

theorem base_distinct : players.all (fun p => [true,false].all fun ahr =>
    decide ((bases p ahr).map faceNumber).Nodup) = true := by decide +kernel

theorem base_index {x p ahr} (hit : x ∈ bases p ahr) :
    ∃ k n limit b g, x = ident p k n ∧ 0 < n ∧ n ≤ limit ∧ bonus k = false ∧
      issuedRow (ownerSide p) k limit b g ∈ actionRows ∧ (g = "AHR" → ahr = true) := by
  obtain ⟨row,m,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,k,n,b,g,rfl⟩ := data_row m
  rw [issuedRow,basePart] at h
  split at h
  · rename_i test
    obtain ⟨rfl,group⟩ := test
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have check : actionRows.all (fun a => match a with
      | .pair _ (.pair (.key _ name) (.pair _ (.pair _ (.key _ title)))) =>
        !bonus name || title == "授予"
      | _ => false) = true := by decide +kernel
    have allowed : (!bonus k || g == "授予") = true := List.all_eq_true.mp check _ m
    refine ⟨k,i+1,n,b,g,rfl,Nat.succ_pos _,List.mem_range.mp hi,?_,m,?_⟩
    · rcases group with rfl|⟨_,rfl⟩ <;> simpa using allowed
    · rcases group with rfl|⟨ok,_⟩
      · intro z; contradiction
      exact fun _ => ok
  contradiction

theorem base_eval {lib s env p u} (mode : s.now.lookup "m" = some u) :
    eval lib s (("发给",.key "席" p)::env) (dealBase (v "发给")) =
      .ok (.many .seq entryT (starts p (u == .key "模组" "AHR"))) := by
  unfold dealBase starts bases
  rw [List.map_flatMap]
  refine flat_rows (encode := id) (xs := actionRows) (a := Constants.actionT)
    (by rw [eval.eq_1,List.map_id]; rfl) ?_
  intro x mem prev
  obtain ⟨u',k,n,b,g,rfl⟩ := data_row mem
  let ahr := u == V.key "模组" "AHR"
  have test : ∀ vs : Row, eval lib s vs (moduleIs "AHR") = .ok (.b ahr) := by
    intro vs
    rw [moduleIs,E.eq,eval.eq_5,field_now mode,E.key,eval.eq_1]
    rfl
  refine ⟨entryT,?_⟩
  let r := v "牌表行"
  let flag := both (r.first.eq (side (v "发给"))) (either ((group r).eq (.key "牌组" "基础"))
    (both (moduleIs "AHR") ((group r).eq (.key "牌组" "AHR"))))
  let ctx := ("牌表行",issuedRow u' k n b g)::("累计." ++ "牌表行",.many .seq entryT prev)::
    ("发给",V.key "席" p)::env
  let on := u' = ownerSide p ∧ (g = "基础" ∨ (ahr = true ∧ g = "AHR"))
  have spec : eval lib s ctx flag = .ok (.b (decide on)) := by
    by_cases who : p = "J" <;>
      simp [ctx,flag,r,on,both,either,E.eq,side,isJ,seat,E.key,E.b,group,v,E.first,E.second,
        eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,issuedRow,
        Bind.bind,Except.bind,Pure.pure,Except.pure,test,Unary.apply,Binary.apply,who,ownerSide]
    all_goals split <;> simp_all
    all_goals by_cases h : g = "基础" <;> by_cases h' : g = "AHR" <;> cases ahr <;> simp_all
  rw [eval.eq_6]
  simp only [id]
  dsimp only [ctx,flag,r] at spec
  rw [spec]
  simp only [Bind.bind,Except.bind]
  simp only [basePart,issuedRow]
  by_cases live : on
  · simp only [decide_eq_true live,if_true]
    unfold on ahr at live
    rw [if_pos live]
    unfold collect
    have seq : ∀ xs : List Nat, (xs.map fun i => ident p k (i+1)).map inHands =
        xs.flatMap (fun i => [inHands (ident p k (i+1))]) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append,ih]
    rw [seq]
    apply flat_rows (encode := V.n) (a := .nat)
    · simp [copies,v,E.first,E.second,issuedRow,eval.eq_2,eval.eq_4,List.lookup_cons,need,
        Bind.bind,Except.bind,Unary.apply]
    intro i _ prior
    refine ⟨entryT,?_⟩
    simp [v,inHand,vacant,uniqueCard,inc,E.first,E.second,E.key,E.one,E.pair,E.n,zone,issuedRow,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,Unary.apply,inHands,ident,handValue,V.ty,entryT,
      instanceT,actionT,Deal.seatT,placeT,whereT,zoneT]
  · simp only [decide_eq_false live,Bool.false_eq_true,if_false]
    unfold on ahr at live
    rw [if_neg live,E.empty,eval.eq_1]
    rfl

end Rule.Zone
