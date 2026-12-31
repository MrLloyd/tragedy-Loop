import Protagonist.ModuleEndWritten

/-! 正式 F2.槽求值产出的表逐列解码。来源袋保留重复记录，与
    制作语义槽的来源顺序完全一致，后续来源省写才可依此复原。 -/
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

def bag (x : Slot) := V.many .bag sourceT (x.sources.map CastWire.source)

def encoded (x : Slot) : V := V.pair (Real.pair x) (bag x)

def readRule : V → Result (String × Nat)
  | .pair (.key _ k) (.n n) => pure (k,n)
  | _ => throw "F2.槽 来源格式"

theorem decode_rule {vs : List V} {xs}
    (well : Elements vs sourceT) (run : List.mapM readRule vs = .ok xs) :
    vs = xs.map CastWire.source := by
  induction vs generalizing xs with
  | nil => cases run;rfl
  | cons v vs ih =>
    obtain ⟨a,b,rfl,ta,tb⟩ := typed_pair (well v List.mem_cons_self)
    obtain ⟨k,rfl⟩ := typed_key ta
    obtain ⟨n,rfl⟩ := typed_nat tb
    rw [List.mapM_cons] at run
    obtain ⟨_,one,more⟩ := ok_bind run
    cases one
    obtain ⟨ys,rest,all⟩ := ok_bind more
    cases all
    rw [List.map_cons,← ih (fun a m => well a (List.mem_cons_of_mem _ m)) rest]
    rfl

theorem decode_slot {v : V} (well : Typed v slotT) (run : Make.slot v = .ok x) :
    v = encoded x := by
  obtain ⟨a,b,rfl,ta,tb⟩ := typed_pair well
  obtain ⟨u,w,rfl,tu,tw⟩ := typed_pair ta
  obtain ⟨front,rfl⟩ := typed_key tu
  obtain ⟨xs,rfl,ys⟩ := typed_many tb
  rw [Make.slot] at run
  obtain ⟨sources,sent,applied⟩ := ok_bind run
  have eq := decode_rule (xs:=sources) ys sent
  subst xs
  rcases typed_opt tw with rfl|⟨value,rfl,t⟩
  · cases applied; rfl
  · obtain ⟨back,rfl⟩ := typed_key t
    cases applied; rfl

theorem decode_stock {vs : List V} (well : Elements vs slotT)
    (run : List.mapM Make.slot vs = .ok stock) : vs = stock.map encoded := by
  induction vs generalizing stock with
  | nil => cases run;rfl
  | cons v vs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨x,slot,more⟩ := ok_bind run
    obtain ⟨xs,tail,done⟩ := ok_bind more
    cases done
    rw [List.map_cons,decode_slot (well v List.mem_cons_self) slot,ih (fun a m =>
      well a (List.mem_cons_of_mem _ m)) tail]

theorem actual_stock {p : Structure} (load : Make.loadSlots r.m p = .ok g.p) :
    eval (SlotValid.deps.drop 4) (SlotValid.view (Make.fieldRow r.m p)) SlotValid.unitRow slotExpr =
      .ok (.many .seq slotT (g.p.slots.map encoded)) := by
  have root : locate "F2.槽" Casting.library =
      some (pureDef "F2.槽" (seqT slotT) slotExpr,SlotValid.deps.drop 4) := rfl
  unfold Make.loadSlots at load
  obtain ⟨_,query,more⟩ := ok_bind load
  split at more <;> try contradiction
  obtain ⟨_,_,more⟩ := ok_bind more
  split at more <;> try contradiction
  obtain ⟨_,decode,done⟩ := ok_bind more
  obtain ⟨_,_,_,read,valid,ty⟩ := (SlotValid.root root).mp query
  cases ty
  have data := decode_stock (members ⟨rfl,valid⟩) decode
  have same := congrArg Structure.slots (Except.ok.inj done)
  rw [←same]
  rw [data] at read
  exact read

end ConditionCard

end Joint.ModuleSupport.Delta
