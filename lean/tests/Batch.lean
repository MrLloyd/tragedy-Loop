import Model.Batch
open Forward
def c : Config := {(default : Config) with m := "FS", roster := ["医生","从者","大小姐","职员"].map (fun a => Casting.mk a (some Config.common) (some "医院") [])}
def b (n : Nat) : Board :=
  {loc := [("医生","医院"),("从者","医院"),("大小姐","医院"),("职员","都市")],
   tokens := [(("医院","密"),n),(("从者","护"),1)]}
def accident (n : Nat) (lim : Limits := {}) :=
  (commit c (b n) lim (hospital c (b n) "FS.E2")).toOption
#guard (accident 0).map (·.killed) == some []
#guard (accident 1).map (·.killed) == some ["医生","从者"]
#guard (accident 1).map (·.demands) == some []
#guard (accident 2).map (·.demands) == some ["主人公死亡"]
#guard (accident 2).map (·.board.count "从者" "护") == some 0
#guard (accident 3 {soldier := true}).map (·.demands) == some []
#guard (commit c (b 0) {} [⟨"甲",.kill "大小姐",2⟩]).toOption.map (·.killed) == some ["从者"]
#guard (commit c (b 0) {} [⟨"甲",.kill "大小姐",1⟩]).toOption.map (·.killed) == some []
#guard (commit c (b 2) {} [⟨"甲",.add ("医院","密"),2⟩]).toOption.map (·.board.count "医院" "密") == some 3
#guard (commit c (b 1) {} [⟨"甲",.remove ("医院","密"),1⟩,⟨"乙",.transfer ("医院","密") ("医生","密"),1⟩]).toOption.map (·.board.count "医生" "密") == some 0
