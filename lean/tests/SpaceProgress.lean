import Rules.Progress

open Rule Rule.Progress Rule.Casting Rule.Space.Cost

#print axioms coverage
#print axioms all_modes
#print axioms letters_H
#print axioms tail_H

/- 漏掉地址、错误的字母写入、遗失资格、错误进入 C 推理、同时排除三人。 -/
example : listedDest ⟨"分流",.auto,.jump "缺入口"⟩ = false := by decide +kernel
example : protectsLetters
    (Flow.std "字母" 4 [("letters",klist "文本" ["A","A","C"])] Flow.silent (Flow.next "商议")) = false :=
  by decide +kernel
example : finalTarget (Flow.std "分流" 83 [] Flow.silent []) preparing (.jump "决战准备") = false :=
  by decide +kernel
example : finalTarget (Flow.std "分流" 83 Round.endPatch Flow.silent []) preparing (.jump "整组推理") = false :=
  by decide +kernel
example : ¬ SomeHero (["LL.R10","LL.R11","LL.R8"].map (V.key "规则")) := by
  intro absent
  apply absent
  exact ⟨List.mem_map.mpr ⟨"LL.R10",by simp,rfl⟩,List.mem_map.mpr ⟨"LL.R11",by simp,rfl⟩,
    List.mem_map.mpr ⟨"LL.R8",by simp,rfl⟩⟩
example : ¬ Latin ["A","A","C"] := by unfold Latin; decide +kernel
example : 0 < (Rule.Space.Domain.power 0 ([] : List V)).card := by decide +kernel
example : (Rule.Space.Domain.power 1 ([] : List V)).card = 0 := by decide +kernel
