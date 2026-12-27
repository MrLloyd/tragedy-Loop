import Calculus.Control
open Rule Rule.Control
def n : Frame := ⟨"续",[]⟩
def c : Frame := ⟨"中断",[]⟩
def table : List Entry := [⟨"续",[]⟩,⟨"中断",[]⟩]
def call : Block := .invoke (.thenDo (.unit n) (.batch n [c])) n c

example : acceptsTail table (call.push []) := by
  rw [stack_compose]
  simp [call,Block.ok,Valid,table,n,c,acceptsTail]
example : ¬acceptsTail [⟨"续",[]⟩] [.resume n c] := by
  simp [acceptsTail,Work.ok,Valid,n,c]
example : ¬acceptsTail [⟨"中断",[]⟩] [.resume n c] := by
  simp [acceptsTail,Work.ok,Valid,n,c]
example : leave true [] = .error "丢失调用返回" := rfl
example : enter [] = .error "丢失续点" := rfl
#print axioms Rule.Control.stack_compose
#print axioms Rule.Control.return_safe
