import Protagonist.ModuleEndStockAt

/-! 每个 F2 生成槽必有非空来源。分拆项只传递单一来源，限额项的
    合计大于上限才能生成，故即使来源表被转成袋也不可能变空。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace ConditionCard
open Rule.Space
variable {x y w : Slot} {stock : List Slot} {code : Nat}

variable {snap : Snapshot} {lib : Library} {face out : V}

def blank (face : V) := V.pair face (.many .bag sourceT [])

theorem one_nonempty {x : E} (run : eval lib snap env (.one .bag x) =
    .ok (.many .bag sourceT [])) : False := by
  rw [E.one,eval.eq_4] at run
  obtain ⟨v,_,eq⟩ := ok_bind run
  simp [Unary.apply,V.pack,arrange] at eq

theorem split_nonempty {x arg : E} (run : eval lib snap env (arg.pair (.one .bag x)) =
    .ok (blank face)) : False := by
  obtain ⟨a,b,_,read,hit⟩ := Event.Bound.bin_result run
  cases hit
  exact one_nonempty read

theorem extra_nonempty (run : eval lib snap env FSTable.extra = .ok out)
    (mem : Has (blank face) out) : False := by
  unfold FSTable.extra at run
  dsimp only [slotExpr,E.cat] at run
  rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
  · rw [E.one,eval.eq_4] at yes
    obtain ⟨x,one,finish⟩ := ok_bind yes
    obtain ⟨_,_,_,e,h⟩ := mem
    cases finish;cases e
    exact split_nonempty ((List.mem_singleton.mp h).symm ▸ one)
  · exact Ledger.Power.void no mem

theorem source_nonempty {f prev}
    (run : eval (SlotValid.deps.drop 4) snap (("面",f)::("累计.面",prev)::SlotValid.unitRow)
      FSTable.body = .ok out) (mem : Has (blank face) out) : False := by
  unfold FSTable.body at run
  dsimp only [slotExpr,flat,E.cat] at run
  rw [eval.eq_7] at run
  obtain ⟨src,group,rest⟩ := ok_bind run
  rw [eval.eq_7] at rest
  obtain ⟨count,total,next⟩ := ok_bind rest
  rw [eval.eq_7] at next
  obtain ⟨cap,_,result⟩ := ok_bind next
  rcases or_cond result with ⟨small,capped⟩|⟨_,split⟩
  · obtain ⟨_,b,_,read,complete⟩ := Event.Bound.bin_result (from_replicate capped mem)
    cases complete
    obtain ⟨_,_,zs,_,rfl,_,_⟩ := flat_trace group
    simp [v,eval.eq_4,eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind,
      Unary.apply,V.pack,arrange] at read
    have nil : zs = [] := by
      apply List.eq_nil_of_length_eq_zero
      have eq := congrArg List.length read
      simpa only [List.length_mergeSort] using eq
    subst zs
    rw [eval.eq_8,v,eval.eq_2,E.n,eval.eq_1] at total
    cases total
    cases cap <;> simp [lt,eval.eq_5,v,eval.eq_2,List.lookup_cons,need,Bind.bind,
      Except.bind,Binary.apply,Pure.pure,Except.pure] at small
  · obtain ⟨_,_,_,_,_,_,repeated,has⟩ := Ledger.Power.flat_member split mem
    exact split_nonempty (from_replicate repeated has)

theorem nonempty {p : Structure} (load : Make.loadSlots r.m p = .ok g.p)
    (m : x ∈ g.p.slots) : x.sources ≠ [] := by
  intro bad
  have data := actual_stock load
  have inside : Has (blank (Real.pair x)) (.many .seq slotT (g.p.slots.map encoded)) := by
    have eq : encoded x = blank (Real.pair x) := by rw [encoded,bag,bad];rfl
    exact ⟨_,_,_,rfl,eq ▸ List.mem_map_of_mem m⟩
  rw [FSTable.split_slot] at data
  rcases Agree.from_cat data inside with ⟨_,extra,hit⟩|⟨_,rows,hit⟩
  · exact extra_nonempty extra hit
  obtain ⟨_,_,_,_,_,_,part,used⟩ := Ledger.Power.flat_member rows hit
  exact source_nonempty part used

end ConditionCard

end Joint.ModuleSupport.Delta
