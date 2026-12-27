import Model
open Forward

def heroCard (name : String) (i : Hero := 0) : Card := ⟨.hero i,name,1,by decide⟩
def masterCard (name : String) : Card := ⟨.author,name,1,by decide⟩
def dayBoard (cs : List Card) (a := "医生") : Board :=
  {loc := [("医生","医院")],zones := cs.map (·,.revealed a)}

def net (cs : List Card) (k : String) (c : Config := default) (dec := false) : Nat :=
  bag (counters c (dayBoard cs) [] dec) (if dec then .remove ("医生",k) else .add ("医生",k))
def hope := heroCard "希望+1"
def masks := ["禁止友好","禁止不安"].map masterCard
def ban := heroCard "禁止密谋"
def wm (n : Nat) :=
  let b := dayBoard [masterCard "密谋+2",ban]
  let z := (heroCard "禁止密谋" 1,Zone.revealed "医院")
  bag (counters {(default : Config) with m := "WM"} {b with meter := some n,zones := z :: b.zones} [] false)
    (.add ("医生","密"))

#guard Tables.actions.length == 21
#guard (startingCards default .author).length == 10
#guard (startingCards default (.hero 0)).length == 8
#guard (startingCards {(default : Config) with m := "AHR"} .author).length == 11
#guard (startingCards {(default : Config) with m := "AHR"} (.hero 1)).length == 9
#guard net [masterCard "不安+1",heroCard "不安+2"] "不安" == 3
#guard net [masterCard "友好+1",heroCard "友好+2"] "友" == 3
#guard net [heroCard "不安+1",masterCard "不安+1"] "不安" == 2
#guard net [masterCard "不安-1",heroCard "不安-1"] "不安" default true == 2
#guard net (masks ++ [heroCard "不安-1"]) "不安" default true == 0
#guard net (masks ++ [heroCard "友好+1"]) "友" == 0
#guard net (masks ++ [heroCard "不安+2"]) "不安" == 0
#guard net (masks ++ [heroCard "希望+1"]) "希" == 1
#guard net (masks ++ [masterCard "绝望+1"]) "绝" == 1
#guard net [hope,heroCard "希望+1" 2] "友" == 2
#guard net (masks ++ [hope,heroCard "希望+1" 2]) "友" == 0
#guard net [masterCard "密谋+1",ban] "密" == 0
#guard net [masterCard "密谋+2"] "密" == 2
#guard wm 2 == 2 && wm 3 == 0
#guard axes default (dayBoard [masterCard "斜向移动",heroCard "禁止移动"]) == []
#guard axes default (dayBoard [masterCard "横向移动",heroCard "竖向移动"]) == [⟨"G6","医生","学校"⟩]
#guard axes default (dayBoard [masterCard "竖向移动",heroCard "横向移动"]) == [⟨"G6","医生","学校"⟩]
#guard axes default (dayBoard [masterCard "斜向移动",heroCard "横向移动"]) == [⟨"G6","医生","都市"⟩]
#guard axes {(default : Config) with x := ["MZ.R7"]} (dayBoard [masterCard "禁止友好",heroCard "横向移动"]) == []
#guard Tables.actions.all fun a =>
  let card := if a.key.startsWith "J." then masterCard (a.key.drop 2) else heroCard (a.key.drop 2)
  let limited := ["H.禁止移动","H.不安-1","H.不安+2","H.友好+2","J.斜向移动","J.绝望+1","J.密谋+2"].contains a.key
  recover 0 card (.revealed "医院") == some (if limited then .used else .hand)

def doubleBan (m : String) (x : Nat) :=
  let z := (heroCard "禁止密谋" 1,Zone.revealed "医院")
  let b := dayBoard [masterCard "密谋+1",ban]
  bag (counters {(default : Config) with m} {b with meter := if m == "WM" then some x else none, zones := z::b.zones}
    [] false) (.add ("医生","密"))
#guard doubleBan "BTX" 0 == 1 && doubleBan "WM" 2 == 1 && doubleBan "WM" 3 == 0
