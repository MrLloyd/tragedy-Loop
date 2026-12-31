import Protagonist.CastWire
import Protagonist.CastAt
namespace Joint.CastWire
open Lean Rule CastStage SlotRelation
variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

theorem source_map {f : Json → Result V} {k : List V → Result V}
    {xs : List (String × Nat)} {v : V}
    (each : ∀ x, f (toJson x) = .ok (source x))
    (finish : k (xs.map source) = .ok v) :
    ((xs.map toJson).mapM f >>= k) = .ok v := by
  rw [map_rows each xs]
  exact finish

def vNat (x : Option Nat) := (x.map (V.just ∘ V.n)).getD (.null .nat)
def vKey (k : String) (x : Option String) := (x.map (V.just ∘ V.key k)).getD (.null (.key k))
def keyField (ex : Json) (k t : String) := vKey t (parameter ex k)
def natField (ex : Json) (k : String) := vNat ((ex.getObjValAs? Nat k).toOption)

def other (g : Input) (ex : Json) : Row :=
  [("extra.b",vNat g.p.b),
   ("extra.t",keyField ex "t" "卡"),
   ("extra.added",vKey "身份" g.p.added),
   ("extra.copy",keyField ex "copy" "卡"),
   ("extra.territory",keyField ex "territory" "区域"),
   ("extra.limit",natField ex "limit"),
   ("extra.loop",natField ex "loop"),
   ("extra.day",natField ex "day"),
   ("extra.y2",vKey "规则" g.p.y2)]

theorem extra_map {f : String × Ty → Result (String × V)} {g : Input} {ex : Json}
    (h0 : f ("b",.nat) = .ok ("extra.b",vNat g.p.b))
    (h1 : f ("t",Casting.cardT) = .ok ("extra.t",keyField ex "t" "卡"))
    (h2 : f ("added",Casting.roleT) = .ok ("extra.added",vKey "身份" g.p.added))
    (h3 : f ("copy",Casting.cardT) = .ok ("extra.copy",keyField ex "copy" "卡"))
    (h4 : f ("territory",Casting.areaT) = .ok ("extra.territory",keyField ex "territory" "区域"))
    (h5 : f ("limit",.nat) = .ok ("extra.limit",natField ex "limit"))
    (h6 : f ("loop",.nat) = .ok ("extra.loop",natField ex "loop"))
    (h7 : f ("day",.nat) = .ok ("extra.day",natField ex "day"))
    (h8 : f ("y2",Casting.ruleT) = .ok ("extra.y2",vKey "规则" g.p.y2)) :
    Casting.extras.mapM f = .ok (other g ex) := by
  simp only [Casting.extras,List.mapM_cons,List.mapM_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,Bind.bind,Except.bind]
  rfl

def supplied (g : Input) (n : Option Nat) (c t z : Option String) (a b : Option Nat) :=
  Json.mkObj [("b",toJson g.p.b),
    ("t",toJson t),
    ("added",toJson g.p.added),
    ("copy",toJson c),
    ("territory",toJson z),
    ("limit",toJson n),
    ("loop",toJson a),
    ("day",toJson b),
    ("y2",toJson g.p.y2)]

theorem parameters (dec : Decoded s g cap i d) :
    ∃ n c t z a b, d.ex = supplied g n c t z a b := by
  have h := dec.2.2.2.2.2.1
  unfold Make.extras at h
  dsimp only at h
  obtain ⟨⟨n,c,t,z,a,b⟩,_,eq⟩ := Option.map_eq_some'.mp h
  exact ⟨n,c,t,z,a,b,eq.symm⟩

def expected (s : Seed) (g : Input) (d : Digits) : Row :=
  [("m",.key "模组" s.m),("seats",.n 4),("talk",.n s.talk),("special",.key "文本" ""),
   ("loops",.n s.loops),("days",.n s.days),
   ("calendar",.many .seq Casting.dayT (d.ordered.map day)),
   ("d",vNat s.d),("dProvided",.b s.d.isSome),("title",.key "文本" ""),
   ("y",.key "规则" g.p.y),("x",.many .seq Casting.ruleT (g.p.x.map (V.key "规则"))),
   ("roster",.many .seq Casting.castT (d.ns.map (card g (d.given g))))] ++ other g d.ex

theorem cmp (a b : String) : compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

end Joint.CastWire
