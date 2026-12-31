import Protagonist.CastWireNames

/-! 直接从合法制作证明每一张获配卡出现在 F2.复制 的结果。 -/
namespace Joint.CastWire
open Lean Rule CastStage SlotRelation SlotValid
open Rule.Casting hiding card
open Rule.Deal.Evidence

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

theorem copy_run {r : Row} (ok : Valid r) {z : V}
    (slot : eval deps (view r) unitRow slots = .ok z) :
    ∃ k xs, eval deps (view r) (("槽表",z)::unitRow) baseCards =
      .ok (.many .seq k xs) := by
  obtain ⟨z',read,all⟩ := actualCard ok
  rw [slot] at read
  cases read
  rw [allOf,eval.eq_8,SlotBridge.bindOK] at all
  obtain ⟨value,result,rest⟩ := all
  split at rest <;> try contradiction
  exact ⟨_,_,result⟩

theorem non_mimic {lib : Library} {snap : Snapshot} {prev : V}
    (g : Input) (u : Given) (a : String) (ne : a ≠ "模仿犯") :
    eval lib snap (("制作卡",card g u a)::("累计." ++ "制作卡",prev)::unitRow)
      ((v "制作卡").first.eq (Casting.card "模仿犯")) = .ok (.b false) := by
  simp [v,E.first,E.eq,E.key,eval,card,Casting.card,need,List.lookup_cons,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,ne]

theorem keep_non_mimic {l : Library} {k : Ty} {xs : List V}
    (copy : eval l (view (expected s g d)) unitRow baseExpr = .ok (.many .seq k xs))
    {a : String} (here : a ∈ d.ns) (ne : a ≠ "模仿犯") :
    card g (d.given g) a ∈ xs := by
  simp only [baseExpr,collect] at copy
  obtain ⟨_,_,_,src,eq,fwd,_⟩ := flat_trace copy
  rw [read_roster] at src
  cases eq
  cases src
  obtain ⟨vs,⟨pr,ty,sort,term⟩,sub⟩ :=
    fwd (card g (d.given g) a) (List.mem_map_of_mem here)
  rw [E.one,eval.eq_4,SlotBridge.bindOK] at term
  obtain ⟨val,body,passed⟩ := term
  rw [eval.eq_6,non_mimic g (d.given g) a ne] at body
  have same : eval l (view (expected s g d))
      [("制作卡",card g (d.given g) a),("累计.制作卡",pr),("_单位",.b true)] (v "制作卡") =
      .ok val := body
  rw [v,eval.eq_2] at same
  cases same
  cases passed
  exact sub List.mem_cons_self

theorem actual_presence (dec : Decoded s g cap i d)
    (ok : Valid (expected s g d)) {p : String × Slot} (mem : p ∈ d.given g) :
    Present (expected s g d) (card g [p] p.1) := by
  intro z slot
  obtain ⟨k,xs,copy⟩ := copy_run ok slot
  refine ⟨k,xs,copy,?_⟩
  have loc : locate "F2.复制" deps =
      some (pureDef "F2.复制" (seqT castT) baseExpr,deps.drop 3) := rfl
  rw [baseCards,SlotValid.call loc] at copy
  rw [written_card dec ok mem]
  obtain ⟨here,ne⟩ := given_names dec (List.mem_map_of_mem mem)
  exact keep_non_mimic (l := deps.drop 3) copy here ne

end Joint.CastWire
