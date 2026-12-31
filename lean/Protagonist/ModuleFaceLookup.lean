import Protagonist.ModuleFaceReset
import Protagonist.ModuleSupplies

namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Death

def encodeRow (x : V × V) := V.pair x.1 x.2

theorem fold_selected {xs : List (V × V)} {key result : V} (old : V)
    (present : (key,result) ∈ xs ∨ old = result)
    (only : ∀ v, (key,v) ∈ xs → v = result) :
    xs.foldl (fun r p => if p.1 = key then p.2 else r) old = result := by
  induction xs generalizing old with
  | nil => exact present.resolve_left (by simp)
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun v h => only v (List.mem_cons_of_mem _ h))
    split
    · rename_i eq
      right
      exact only _ (eq ▸ List.mem_cons_self ..)
    · rename_i ne
      exact present.imp_left fun h => (List.mem_cons.mp h).resolve_left (fun e => ne (Prod.mk.inj e).1.symm)

theorem lookup_selected {lib env k src x fallback key t old result} {xs : List (V × V)}
    (data : eval lib snap env src = .ok (.many .seq t (xs.map encodeRow)))
    (defaultValue : eval lib snap env fallback = .ok old)
    (free : Ledger.independent k x) (arg : eval lib snap env x = .ok key)
    (diff : ("命中." ++ k == k) = false)
    (present : (key,result) ∈ xs ∨ old = result)
    (only : ∀ v, (key,v) ∈ xs → v = result) :
    eval lib snap env (Deal.lookup k src x fallback) = .ok result := by
  rw [Deal.lookup,eval_at_fold data defaultValue]
  exact (Ledger.lookup_fold free arg diff xs old).trans (congrArg Except.ok (fold_selected old present only))

def rosterAfter (d : Digits) :=
  d.ns.flatMap fun a => if a == "临时工" then [a,"临时工？"] else [a]

def field (s : Seed) (g : Input) (d : Digits) (a : String) :=
  pair ((exactScope s g d).face a (slot g d a))

def rows (s : Seed) (g : Input) (d : Digits) :=
  (rosterAfter d).map fun a => (V.key "卡" a,field s g d a)

theorem fields_as_rows (s : Seed) (g : Input) (d : Digits) :
    d.ns.flatMap (expand s g d) = (rows s g d).map encodeRow := by
  rw [rows,rosterAfter,List.map_map,List.map_flatMap]
  apply congrArg (fun f => d.ns.flatMap f)
  funext a
  unfold expand
  split <;> rfl

theorem face_unique {v} (m : (V.key "卡" a,v) ∈ rows s g d) : v = field s g d a := by
  obtain ⟨b,_,eq⟩ := List.mem_map.mp m
  have name := (V.key.inj (Prod.mk.inj eq).1).2
  subst b
  exact (Prod.mk.inj eq).2.symm

theorem role_lookup {lib env x} (h : Cast s g d) (rest : Restored s g d snap.now)
    (mem : host a ∈ g.names) (free : Ledger.independent "查表里" x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Deal.lookup "查表里" (f "roleMap") x common) =
      .ok (field s g d a) := by
  have read := h.reload_mem.mpr mem
  rw [fields_as_rows] at read
  rw [Restored,fields_as_rows] at rest
  have fallback : eval lib snap env common = .ok Plot.commonFace := by
    simp [common,single,role,E.key,E.pair,eval,Bind.bind,Except.bind,Binary.apply,Plot.commonFace]
    rfl
  apply lookup_selected (field_now rest) fallback free arg (by decide) _ (fun _ => face_unique)
  obtain ⟨⟨key,r⟩,got,eq⟩ := List.mem_map.mp read
  change V.pair key r = V.pair (.key "卡" a) (field s g d a) at eq
  cases eq
  exact .inl got

end Joint.ModuleSupport.Real
