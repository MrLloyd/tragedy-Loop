import Model.Tables
open Forward Forward.Tables
#guard modules.length == 9
#guard characters.length == 37 && actions.length == 21
#guard rules.length == 103 && identities.length == 110 && incidents.length == 93
#guard (incidents.filter (·.name == "医院事故")).any (·.key == "BTX.E2")
#guard (incidents.filter (·.name == "医院事故")).any (·.key == "FS.E2")
#guard setEq [1,1,2] [2,1] && !bagEq [1,1,2] [2,1] && bagEq [2,1,1] [1,2,1]
#guard (⟨.author, "不安+1", 1, by decide⟩ : Card) != ⟨.author, "不安+1", 2, by decide⟩
#guard (2^128 : Nat) + 1 == 340282366920938463463374607431768211457
#guard (2^128 : Nat) - 2^129 == 0
#guard (-2^128 : Int) + 2^128 == 0
