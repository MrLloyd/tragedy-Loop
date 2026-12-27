import Rules.DeathScene

open Rule Rule.Death

namespace TestArea

def frozen : Snapshot := ⟨[],[],[],[]⟩

def c (a : String) := V.key "卡" a
def z (a : String) := V.key "区域" a
def locs (xs : List (String × String)) :=
  V.many .seq (.pair Neighborhood.card Neighborhood.area)
    (xs.map fun (a,w) => .pair (c a) (z w))

def live := locs [("医生","医院"), ("大小姐","医院"), ("从者","医院"), ("职员","都市"), ("巫女","神社")]
def board (n : Nat) (override : List (String × String) := [])
    (powered := false) (extra : List (String × Nat × Nat) := []) : V :=
  .pair live (.pair (locs override)
    (.pair (.many .seq (.pair Neighborhood.area .nat)
      [.pair (z "医院") (.n n),.pair (z "都市") (.n 2),.pair (z "神社") (.n 1)])
      (.pair (.b powered) (.many .seq (.pair Neighborhood.card (.pair .nat .nat))
        (extra.map fun (a,d,h) => .pair (c a) (.pair (.n d) (.n h)))))))

def expected (kills : List String) (hero : Bool := false) :=
  V.pack .bag requestTy
    ((kills.map fun a => V.pair (.n 77) (.just (c a))) ++
      if hero then [.pair (.n 77) (.null Neighborhood.card)] else [])

def checkCase (lib : Library) (root : String) (input result : V) : IO Unit := do
  match query [] 0 lib frozen root input with
  | .error e => throw (IO.userError (root ++ " " ++ e))
  | .ok out =>
    if out != result then throw (IO.userError s!"{root} 预期 {repr result}，实得 {repr out}")

def cards (k : Kind) (ls : List String) := V.pack k Neighborhood.card (ls.map c)
def defense (soldier : Bool) (others immune guards : List String) : V :=
  .pair (cards .set others) (.pair (cards .set immune) (.pair (cards .bag guards) (.b soldier)))
def changes (dead guards : List String) (hero : Bool) :=
  V.pair (cards .set dead) (.pair (cards .bag guards) (.b hero))

def messageValue (seats : List String) (kind : String) (xs : List String) :=
  V.pair (.many .seq (.key "席") (seats.map (V.key "席")))
    (.pair (.key "文本" kind) (.many .seq text (xs.map (V.key "文本"))))

def public (kind : String) (xs : List String) := messageValue ["J","0","1","2"] kind xs

def sceneTest : IO Unit := do
  let hospital := ["医生","大小姐","从者"]
  let publicDelta := public "盘面"
    ["实物","从者","护","=","撤下",";","角色","从者","=","医院","死",";",
      "角色","医生","=","医院","死",";"]
  let deathMessage := public "主人公死亡" []
  for n in [0,1,2,3] do
    for protectedBySoldier in [true,false] do
      let payload := V.pair (.n 77) (board n)
      let input := V.pair payload (.pair (defense protectedBySoldier [] [] ["从者"]) (.b false))
      let hero := n >= 2 && !protectedBySoldier
      let deltaMessages := (if n == 0 then [] else [publicDelta]) ++
        (if hero then [deathMessage] else [])
      let change := if n == 0 then changes [] [] false else changes ["从者","医生"] ["从者"] hero
      let reqs := expected (if n == 0 then [] else hospital) (n >= 2)
      checkCase scenes "FS.E2/联合" input
        (.pair reqs (.pair change (.many .seq message deltaMessages)))
      checkCase scenes "FS.E2/入口" (.pair (.b false) (.pair (.b true) payload))
        (.pair reqs (.pair (.n 1) (.many .seq message [public "事件" ["医院事故","发生"]])))
      checkCase scenes phenomenon.key
        (.pair (.b true) (.pair (.b (n != 0)) (.key "文本" "医院事故")))
        (.many .seq message (if n == 0 then [public "无现象" ["医院事故"]] else []))
  checkCase scenes "FS.E2/入口" (.pair (.b false) (.pair (.b false) (.pair (.n 77) (board 2))))
    (.pair (expected []) (.pair (.n 0) (.many .seq message [public "事件" ["医院事故","未发生"]])))
  checkCase scenes evidence.key
    (.pair (.key "事件" "FS.E2") (.pair (.n 1) (.pair (.n 2)
      (.many .seq Neighborhood.card [c "医生"]))))
    (.many .seq message [messageValue ["J"] "发生依据" ["FS.E2","1","3","医生"]])
  for (a,loc,twins,virtual,location) in
      [("仙人","学校",false,true,"都市"), ("仙人","学校",true,true,"医院"),
       ("职员","都市",true,false,"神社"), ("医生","医院",false,true,""),
       ("仙人","远方",false,true,"")] do
    checkCase scenes virtualLocation.key
      (.pair (.pair (c a) (z loc)) (.pair (.b twins) (.b virtual)))
      (locs (if location == "" then [] else [(a,location)]))
  let test := fun (others immune guard requests dead used : List String) =>
    checkCase scenes resolve.key
      (.pair (.pair live (defense false others immune guard)) (expected requests))
      (changes dead used false)
  test [] ["大小姐"] ["从者"] ["大小姐","从者"] [] ["从者"]
  test [] ["从者"] ["从者"] ["大小姐","从者"] [] []
  test ["医生"] [] ["从者"] ["医生","医生"] ["从者"] ["从者"]
  test ["医生"] [] ["医生"] ["医生"] [] ["医生"]
  test ["职员"] [] [] ["职员"] ["职员"] []
  test [] [] ["医生"] ["医生","医生","医生"] ["医生"] ["医生"]
  let before := V.pair (cards .set ["甲","乙"]) (.pair (cards .set ["乙"])
    (.pair (cards .bag ["医生"]) (.pair (.b true) (.pair (cards .set ["乙"]) (.b false)))))
  checkCase scenes applyChanges.key (.pair (changes ["医生"] ["医生"] true) before)
    (.pair (cards .set ["甲","医生"]) (.pair (cards .bag [])
      (.pair (cards .set ["乙","医生"]) (.b true))))

def test : IO Unit := do
  let hospital := ["医生","大小姐","从者"]
  for b in bindings do
    let root := (effect b).key
    for n in [0,1,2,3] do
      let target := if b.zone == "医院" then (if n == 0 then [] else hospital) else ["职员"]
      let hero := b.zone == "都市" || n >= 2
      let value := V.pair (.n 77) (board n)
      checkCase library root value (expected target hero)
      checkCase library (entry b).key (.pair (.b true) (.pair (.b false) value))
        (.pair (expected target hero) (.pair (.n 0) (.many .seq message [])))
  let virtual := board 2 [("医生","都市"),("职员","医院")]
  checkCase library "MC.E4/效果" (.pair (.n 77) virtual) (expected ["大小姐","从者","职员"] true)
  checkCase library "MC.E7/效果" (.pair (.n 77) virtual) (expected ["医生"] true)
  checkCase library "LL.E3/效果" (.pair (.n 77) (board 1 [] true
    [("医生",2,0),("从者",0,1),("职员",0,4)])) (expected hospital true)
  checkCase library "LL.E3/效果" (.pair (.n 77) (board 0 [] true
    [("医生",0,2),("从者",1,0)])) (expected [])
  let altered : List Binding :=
    ⟨"FS.E2","医院事故","都市"⟩ :: bindings.tail ++ [⟨"实验.E","实验","神社"⟩]
  let testLib := package altered
  let payload := V.pair (.n 77) (board 0)
  checkCase testLib "FS.E2/效果" payload (expected ["职员"] true)
  checkCase testLib "实验.E/效果" payload (expected ["巫女"])
  checkCase testLib "BTX.E2/效果" payload (expected [])
  checkCase library "FS.E2/效果" payload (expected [])
  if approved (scenePackage altered) || !approved scenes then
    throw (IO.userError "正式基线误接实验包")
  sceneTest
  IO.println "G10 九条事件绑定，阈值、虚位、LL 修正、AI 调用、实验包、联合死亡、替死、护卫及四席公告通过。"

end TestArea

def main : IO Unit := TestArea.test
