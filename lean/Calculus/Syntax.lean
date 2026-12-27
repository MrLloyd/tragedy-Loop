import Calculus.Value
open Lean
namespace Rule

inductive Unary where
  | text | fst | snd | not | just | present | len | range | cast (k : Kind)
  | one (k : Kind)
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Binary where
  | joinText | pair | eq | le | lt | add | sub | mul | div | mod | append | member | index
  | getD | and | or | count | replicate
  deriving DecidableEq, Repr, ToJson, FromJson

inductive View where
  | now | frozen | past
  deriving DecidableEq, Repr, ToJson, FromJson

/-- 共享式只绑定一个积参数。变量查找按最近绑定，引用进入独立的词法环境。 -/
inductive E where
  | lit (v : V)
  | var (name : String)
  | field (view : View) (name : String)
  | un (op : Unary) (x : E)
  | bin (op : Binary) (x y : E)
  | cond (test yes no : E)
  | bind (name : String) (x body : E)
  | fold (item acc : String) (xs init body : E)
  | call (key : String) (arg : E)
  deriving DecidableEq, Repr, ToJson, FromJson

structure Formula where
  key : String
  arg : String
  input : Ty
  output : Ty
  body : E
  deriving Repr, ToJson, FromJson, DecidableEq

abbrev Library := List Formula

/-- 只允许时点表声明的字段。冻结副本、历史、常量没有写入接口。 -/
structure Field where
  name : String
  ty : Ty
  read : List (Nat × View)
  write : List Nat
  deriving Repr, DecidableEq, ToJson, FromJson

abbrev Schema := List Field

structure Snapshot where
  now : Row
  frozen : Row
  past : List Row
  pastTy : Layout := []
  deriving Repr, DecidableEq

abbrev Result := Except String

def E.n (n : Nat) : E := .lit (.n n)
def E.b (b : Bool) : E := .lit (.b b)
def E.key (s v : String) : E := .lit (.key s v)
def E.empty (k : Kind) (t : Ty) : E := .lit (.many k t [])
def E.first (x : E) := E.un .fst x
def E.second (x : E) := E.un .snd x
def E.size (x : E) := E.un .len x
def E.eq (x y : E) := E.bin .eq x y
def E.cat (x y : E) := E.bin .append x y
def E.pair (x y : E) := E.bin .pair x y
def E.one (k : Kind) (x : E) := E.un (.one k) x
def E.has (xs x : E) := E.bin .member xs x

end Rule
