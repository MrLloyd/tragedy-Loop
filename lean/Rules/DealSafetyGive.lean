import Rules.DealSafetyFold

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

def actionRows := match Constants.actions with | .many _ _ xs => xs | _ => []
def baseRow (j : Bool) (name : String) (copies : Nat) : V :=
  .pair (.key "阵营" (if j then "J" else "H"))
    (.pair (.key "牌" name) (.pair (.n copies) (.pair (.b false) (.key "牌组" "基础"))))
def baseId (owner kind : String) := V.pair (.key "席" owner) (.pair (.key "牌" kind) (.n 1))

theorem rows_certified (p : String) (id : V) (h : id ∈ reusable p (p == "J")) :
    ∃ kind amount, id = baseId p kind ∧ 0 < amount ∧
      baseRow (p == "J") kind amount ∈ actionRows := by
  by_cases j : p = "J"
  · subst p
    simp only [reusable,beq_self_eq_true,if_true,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨"竖向移动",1,rfl,by decide,List.mem_iff_getElem?.mpr ⟨3,rfl⟩⟩
    · exact ⟨"不安+1",2,rfl,by decide,List.mem_iff_getElem?.mpr ⟨5,rfl⟩⟩
    · exact ⟨"横向移动",1,rfl,by decide,List.mem_iff_getElem?.mpr ⟨17,rfl⟩⟩
  · have ne : (p == "J") = false := by simp [j]
    simp only [reusable,ne,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,List.mem_singleton] at h
    exact ⟨"禁止密谋",1,h,by decide,by rw [ne]; exact List.mem_iff_getElem?.mpr ⟨7,rfl⟩⟩

theorem base_contains {s env lib p id result}
    (run : eval lib s (("发给",.key "席" p)::env) (dealBase (v "发给")) = .ok result)
    (mem : id ∈ reusable p (p == "J")) : Has (.pair id handValue) result := by
  obtain ⟨kind,n,rfl,positive,hit⟩ := rows_certified p id mem
  unfold dealBase at run
  refine flat_has run (ty := Constants.actionT) (by rw [eval.eq_1]; rfl) ?_ hit
  intro prev next step
  rw [eval.eq_6] at step
  obtain ⟨b,cond,body⟩ := ok_bind step
  have yes : b = .b true := by
    by_cases j : p = "J" <;>
      simp [v,E.first,E.second,E.key,E.eq,side,isJ,seat,both,either,E.b,group,baseRow,
        eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,j] at cond <;>
      exact cond.symm
  subst b
  dsimp only [if_true] at body
  unfold collect at body
  refine flat_has body (item := .n 0) (ty := .nat) (xs := (List.range n).map V.n) ?_ ?_
    (List.mem_map.mpr ⟨0,List.mem_range.mpr positive,rfl⟩)
  · simp [copies,v,E.first,E.second,baseRow,eval.eq_2,eval.eq_4,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply]
  · intro z value got
    simp [v,inHand,vacant,uniqueCard,inc,E.first,E.second,E.key,E.one,E.pair,E.n,zone,baseRow,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,Unary.apply] at got
    subst value
    exact ⟨_,_,_,rfl,by simp [baseId,handValue]⟩

end Rule.Deal.Evidence

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

def players := ["0","1","2","J"]

theorem dealt_contains {s env lib p id result}
    (run : eval lib s env dealt = .ok result) (seat : p ∈ players)
    (mem : id ∈ reusable p (p == "J")) : Has (.pair id handValue) result := by
  rw [dealt,eval.eq_7] at run
  obtain ⟨flags,_,k⟩ := ok_bind run
  rw [eval.eq_8,deals,klist,eval.eq_1] at k
  obtain ⟨_,e,h⟩ := ok_bind k
  cases e
  obtain ⟨initial,_,ran⟩ := ok_bind h
  refine fold_has ran ?_ ?_ (.inr
    (List.mem_map.mpr ⟨p,seat,rfl⟩ : V.key "席" p ∈ players.map (V.key "席")))
  · intro prev owner next branch old
    apply chosen branch
    · intro yes
      refine cat_right yes ?_
      intro ys cat
      refine cat_left cat ?_
      intro x looked
      simp [v,eval.eq_2,List.lookup_cons,need] at looked
      exact looked ▸ old
    · intro no
      refine cat_left no ?_
      intro x looked
      simp [v,eval.eq_2,List.lookup_cons,need] at looked
      exact looked ▸ old
  · intro prev next branch
    apply chosen branch
    · intro yes
      refine cat_right yes ?_
      intro ys cat
      exact cat_right cat (fun _ e => base_contains e mem)
    · intro no
      exact cat_right no (fun _ e => base_contains e mem)

theorem stocked_of_records {xs : List Token} {p : String}
    (found : ∀ id ∈ reusable p (p == "J"), V.pair id handValue ∈ xs.map Token.value) :
    Stocked xs p := by
  intro x hx
  obtain ⟨a,mem,e⟩ := List.mem_map.mp (found _ hx)
  obtain ⟨name,n,rfl,_,_⟩ := rows_certified p x hx
  have own : a.owner = p := by
    have eq := (V.pair.inj e).1
    exact (V.key.inj (V.pair.inj eq).1).2
  have location : a.spot = "手中" :=
    (V.key.inj (V.pair.inj (V.pair.inj e).2).1).2
  exact List.mem_flatMap.mpr ⟨a,mem,by simp [Token.available,own,location,(V.pair.inj e).1]⟩

theorem dealt_stocked {s env lib xs}
    (run : eval lib s env dealt = .ok (.many .seq entryT (xs.map Token.value))) :
    ∀ p ∈ players, Stocked xs p := by
  intro p hp
  apply stocked_of_records
  intro id mem
  obtain ⟨_,_,_,eq,hit⟩ := dealt_contains run hp mem
  cases eq
  exact hit

end Rule.Deal.Evidence

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

theorem decode_entry {x} (ok : Typed x entryT) : ∃ a : Token, x = a.value := by
  obtain ⟨id,dst,rfl,card,zone⟩ := typed_pair ok
  obtain ⟨owner,serial,rfl,seat,info⟩ := typed_pair card
  obtain ⟨kind,i,rfl,action,nat⟩ := typed_pair info
  obtain ⟨position,loc,rfl,where_,opt⟩ := typed_pair zone
  obtain ⟨p,rfl⟩ := typed_key seat
  obtain ⟨face,rfl⟩ := typed_key action
  obtain ⟨number,rfl⟩ := typed_nat nat
  obtain ⟨spot,rfl⟩ := typed_key where_
  rcases typed_opt opt with rfl|⟨z,rfl,pos⟩
  · exact ⟨⟨p,face,number,spot,none⟩,rfl⟩
  · obtain ⟨target,rfl⟩ := typed_key pos
    exact ⟨⟨p,face,number,spot,some target⟩,rfl⟩

theorem decode_entries {xs} (ok : Elements xs entryT) :
    ∃ records : List Token, xs = records.map Token.value := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := decode_entry (ok x (by simp))
    obtain ⟨rest,rfl⟩ := ih (fun y h => ok y (by simp [h]))
    exact ⟨a::rest,rfl⟩

theorem deal_total {σ pt lib env types path s}
    (full : Complete σ s) (closed : Closed σ pt lib) (fit : Fits env types)
    (typed : infer σ pt lib types path dealt = .ok (.many .seq entryT)) :
    ∃ xs : List Token, eval lib (restrict σ pt s) env dealt = .ok (.many .seq entryT (xs.map Token.value)) ∧
      ∀ p ∈ players, Stocked xs p := by
  obtain ⟨v,run,t⟩ := eval_total (complete_reads full _) closed fit typed
  obtain ⟨rows,rfl,good⟩ := typed_many t
  obtain ⟨xs,rfl⟩ := decode_entries good
  exact ⟨xs,run,dealt_stocked run⟩

end Rule.Deal.Evidence
