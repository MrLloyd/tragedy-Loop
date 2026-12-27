import Rules.RosterHand
import Rules.ProgressSplit

/-! G5 轮初复原只选取已到登场时刻的制作卡，G9 决战取全部制作卡。
    两者均按 F2 初区放置，手下取最近选择。候场缺省值不可达。 -/
namespace Rule.Position
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Ledger
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace InitialLocation

def entry (name : String) :=
  let a := v name
  let z := E.cond (a.first.eq (card "手下")) (f "henchman") (castOrigin a)
  E.one .seq (a.first.pair (Casting.get z (area "候场")))

def legal (name : String) (body : E) :=
  body = entry name ∨ ∃ g, body = .cond g (entry name) (.empty .seq locT)

def emits (a u : V) := u = V.many .seq locT [] ∨
  ∃ z ∈ "远方" :: boardNames, u = .many .seq locT [.pair a (.key "区域" z)]

def placed (row : V) := ∃ z ∈ "远方" :: boardNames, row = .pair (Invariant.key row) (.key "区域" z)

theorem written_row {c first s r lib env name body out}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (atPc : s.pc = pcAt "决战准备" ∨ s.pc = pcAt "复原")
    (shape : legal name body)
    (mem : r ∈ Invariant.items s.now "roster")
    (run : eval lib (view 0 s) ((name,r)::env) body = .ok out) : emits (Invariant.key r) out := by
  have one : eval lib (view 0 s) ((name,r)::env) (entry name) = .ok out ∨
      out = .many .seq locT [] := by
    rcases shape with rfl|⟨_,rfl⟩
    · exact .inl run
    · rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
      · exact .inl yes
      · rw [E.empty,eval.eq_1] at no
        cases no
        exact .inr rfl
  rcases one with step|empty
  · obtain ⟨_,xs,_,_,read,well⟩ := read_roster init reach
    have inside : r ∈ xs := by simpa only [Invariant.items,read] using mem
    obtain ⟨a,t,rfl,ta,tt⟩ := typed_pair (well _ inside)
    obtain ⟨k,rfl⟩ := typed_key ta
    obtain ⟨id,b,rfl,_,tb⟩ := typed_pair tt
    obtain ⟨z,tail,rfl,_,_⟩ := typed_pair tb
    rcases (reachable_roster init reach).start _ _ _ _ mem with ⟨same,_⟩|⟨different,w,m,rfl⟩
    · have hand : V.key "卡" "手下" ∈ Invariant.names s.now :=
        List.mem_map.mpr ⟨_,mem,same⟩
      obtain ⟨w,m,choice⟩ := reachable_henchman init reach atPc hand
      have grant : grant Round.program.schema 0 .now "henchman" = some (.opt areaT) := by decide +kernel
      have read := (window grant).trans choice
      refine .inr ⟨w,List.mem_cons_of_mem _ m,?_⟩
      simp [entry,v,E.one,E.pair,E.first,E.eq,card,area,E.key,Casting.get,eval.eq_6,eval.eq_5,
        eval.eq_4,eval.eq_2,eval.eq_1,field_now read,List.lookup_cons,need,Bind.bind,Except.bind,
        Pure.pure,Except.pure,Binary.apply,Unary.apply,same] at step
      rw [← step,same]
      rfl
    · refine .inr ⟨w,m,?_⟩
      simp [entry,v,E.one,E.pair,E.first,E.second,E.eq,card,area,E.key,castOrigin,Casting.get,
        eval.eq_6,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,need,Bind.bind,
        Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,different] at step
      rw [← step]
      rfl
  · exact .inl empty

theorem arrangement {lib s env name body out} {xs zs : List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat body)) (.many .seq locT zs) = .ok out)
    (one : ∀ x ∈ xs, ∀ tail u, eval lib s ((name,x)::tail) body = .ok u → emits (Invariant.key x) u) :
    ∃ ys, out = .many .seq locT (zs ++ ys) ∧
      (ys.map Invariant.key).Sublist (xs.map Invariant.key) ∧ ∀ y ∈ ys, placed y := by
  induction xs generalizing zs with
  | nil => cases run; exact ⟨[],by simp,List.Sublist.refl _,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := ok_bind run
    rw [E.cat,eval.eq_5] at step
    obtain ⟨_,prev,h⟩ := ok_bind step
    rw [read_acc] at prev
    cases prev
    obtain ⟨_,code,e⟩ := ok_bind h
    have remain := fun a m => one a (List.mem_cons_of_mem x (l:=xs) m)
    rcases one _ (List.mem_cons_self ..) _ _ code with rfl|⟨z,inside,rfl⟩
    · cases e
      obtain ⟨ys,eq,sub,pos⟩ := ih (zs := zs ++ []) tail remain
      exact ⟨ys,by simpa using eq,sub.cons _,pos⟩
    · cases e
      let row := V.pair (Invariant.key x) (.key "区域" z)
      obtain ⟨ys,eq,sub,pos⟩ := ih (zs := zs ++ [row]) tail remain
      refine ⟨row::ys,by simpa using eq,sub.cons₂ _,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨_,inside,rfl⟩
      · exact pos _ m

def result (s t : State) := Invariant.uniqueKeys (Invariant.items t.now "loc") ∧
  ∀ a ∈ Invariant.located t.now, a ∈ Invariant.entities s.now ∧ Invariant.destination t.now a

theorem placement {c first s t lib env name body out}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (atPc : s.pc = pcAt "决战准备" ∨ s.pc = pcAt "复原")
    (shape : legal name body)
    (run : eval lib (view 0 s) env (flat name roster locT body) = .ok out)
    (look : t.now.lookup "loc" = some out) : result s t := by
  obtain ⟨_,xs,_,_,read,_⟩ := read_roster init reach
  have grant : grant Round.program.schema 0 .now "roster" = some (seqT castT) := by decide +kernel
  have input := (window grant).trans read
  rw [flat,eval.eq_8,roster,field_now input,E.empty,eval.eq_1] at run
  obtain ⟨ys,rfl,sub,pos⟩ := arrangement (zs:=[]) run (by
    intro x m tail u row
    exact written_row init reach atPc shape (by simpa only [Invariant.items,read] using m) row)
  have names : Invariant.names s.now = xs.map Invariant.key := by
    rw [Invariant.names,Invariant.items,read]
  have rows : Invariant.items t.now "loc" = ys := by rw [Invariant.items,look]; rfl
  rw [← names] at sub
  refine ⟨?_,?_⟩
  · rw [Invariant.uniqueKeys,rows]
    exact sub.nodup (reachable_roster init reach).unique
  intro a mem
  rw [Invariant.located,rows] at mem
  constructor
  · have actual := sub.subset mem
    rw [Invariant.entities]
    split
    · exact List.mem_cons_of_mem _ actual
    · exact actual
  · obtain ⟨row,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨z,whereAt,eq⟩ := pos _ inside
    refine ⟨z,?_,?_⟩
    · rcases List.mem_cons.mp whereAt with rfl|m
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · rw [rows,← eq]
      exact inside

end InitialLocation

theorem reset_position {c first s t}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (src : s.pc = pcAt "复原")
    (result : ∃ env v, eval Round.program.library (view 0 s) env (expr "G5.复原") = .ok v ∧
      t.now.lookup "loc" = some v) : InitialLocation.result s t := by
  obtain ⟨_,_,run,look⟩ := result
  have link : Linked Round.program.library "G5.复原" "_单位" restoreLoc := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call link,restoreLoc] at run
  exact InitialLocation.placement init reach (.inr src) (.inr ⟨_,rfl⟩) run look

theorem duel_position {c first s t}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (src : s.pc = pcAt "决战准备")
    (result : ∃ env v, eval Round.program.library (view 0 s) env Flow.resetLoc = .ok v ∧
      t.now.lookup "loc" = some v) : InitialLocation.result s t := by
  obtain ⟨_,_,run,look⟩ := result
  rw [Flow.resetLoc,collect] at run
  exact InitialLocation.placement init reach (.inl src) (.inl rfl) run look

end Rule.Position
