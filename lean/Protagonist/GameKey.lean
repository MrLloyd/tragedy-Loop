import Rules.Casting
open Lean

/-! 仅在通过 F2 的制作上使用。每层序列有长度前缀，所有自由文字均保存原字符。 -/
namespace Joint.Key

def pack (xs : List String) : String :=
  String.join (xs.map fun s => toString s.length ++ ":" ++ s)

def atom : Json → String
  | .str s => "s" ++ s
  | .num n => "n" ++ toString n
  | _ => "_"

def fld (j : Json) (k : String) := (j.getObjVal? k).toOption.getD .null
def items (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def fields (j : Json) (ks : List String) := pack (ks.map fun k => atom (fld j k))
def face (c : Json) := fields (fld c "role") ["front","back"]
def source (c : Json) : String :=
  let entries := (items (fld c "sources")).map (fun p => pack ((items p).map atom))
  pack (entries.mergeSort (· ≤ ·))

def actor (all : List Json) (c : Json) : String :=
  let b := source c
  let ambiguous := !b.isEmpty && all.any fun d =>
    face c == face d && !(source d).isEmpty && source d != b
  pack [fields c ["name","origin"],face c,if ambiguous then b else ""]

def components (j : Json) : List String :=
  let all := items (fld j "roster")
  let events := (items (fld j "calendar")).map fun d =>
    fields d ["day","title","note","event","actor"]
  [fields j ["m","seats","talk","special","loops","days","d","y"],
   pack ((items (fld j "x")).map atom),
   fields (fld j "extra") (Rule.Casting.extras.map Prod.fst),
   pack (events.mergeSort (· ≤ ·)),pack ((all.map (actor all)).mergeSort (· ≤ ·))]

end Joint.Key

def Joint.gameKey (candidate : Json) : String :=
  Joint.Key.pack (Joint.Key.components candidate)
