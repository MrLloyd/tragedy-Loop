import Calculus.Book

namespace Rule.Casting

def cardT : Ty := .key "卡"
def areaT : Ty := .key "区域"
def roleT : Ty := .key "身份"
def scopeT : Ty := .key "模组"
def ruleT : Ty := .key "规则"
def eventT : Ty := .key "事件"
def actorT : Ty := .key "当事人"
def textT : Ty := .key "文本"
def seqT := Ty.many .seq
def faceT := Ty.pair roleT (.opt roleT)
def sourceT := Ty.pair ruleT .nat
def castT := Ty.pair cardT (.pair (.opt faceT) (.pair (.opt areaT) (seqT sourceT)))
def dayT := Ty.pair .nat (.pair textT (.pair textT (.pair eventT (.pair actorT textT))))
def slotT := Ty.pair faceT (.many .bag sourceT)
def ordT := Ty.pair cardT faceT

def extras : Layout :=
  [("b", .nat), ("t", cardT), ("added", roleT), ("copy", cardT), ("territory", areaT),
   ("limit", .nat), ("loop", .nat), ("day", .nat), ("y2", ruleT)]

def layout : Layout :=
  [("m",scopeT),("seats",.nat),("talk",.nat),("special",textT),("loops",.nat),("days",.nat),
   ("calendar",seqT dayT),("d",.opt .nat),("dProvided",.bit),("title",textT),("y",ruleT),
   ("x",seqT ruleT),("roster",seqT castT)] ++ extras.map fun (k,t) => ("extra." ++ k, .opt t)

def schema : Schema := layout.map fun (k,t) => ⟨k,t,[(0,.now)],[]⟩

def f (k : String) := E.field .now k
def ex (k : String) := f ("extra." ++ k)
def roster := f "roster"
def calendar := f "calendar"
def names := E.call "F1.A" (.b true)
def roles := E.call "F2.f₀" (.b true)
def entities := E.call "F1.C" (.b true)
def slots := E.call "F2.槽" (.b true)
def selected := E.cat (.one .seq (f "y")) (f "x")
def dayTitle (d : E) := d.second.first
def dayNote (d : E) := d.second.second.first
def dayEvent (d : E) := d.second.second.second.first
def dayActor (d : E) := d.second.second.second.second.first
def daySecret (d : E) := d.second.second.second.second.second
def castFace (a : E) := a.second.first
def castOrigin (a : E) := a.second.second.first
def castSources (a : E) := a.second.second.second

end Rule.Casting
