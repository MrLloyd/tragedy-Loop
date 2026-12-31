import Protagonist.ModuleEndSwitch

/-! 制作初区为同一轮的手下选择或唯一制作行的初区。G9 的查询从同一行
    单独筛选并取其初区，不读取轮末所在地，也不读取日历。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace InitialZone
variable {z : String} {snap : Snapshot} {lib : Library} {α : Type}

def Chosen (g : Input) (s : State) (a z : String) :=
  if a = "手下" then s.now.lookup "henchman" = some (.just (.key "区域" z))
  else g.roster.board.lookup a = some z

theorem unique_row {as : List String} (nd : as.Nodup) (mem : a ∈ as) :
    as.filter (· == a) = [a] := by
  induction as with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨notin,single⟩ := List.nodup_cons.mp nd
    by_cases eq : x = a
    · subst x
      rw [List.filter_cons_of_pos (p := fun x => x == a) (beq_self_eq_true _), List.filter_eq_nil_iff.mpr]
      intro y hy yes
      exact notin ((beq_iff_eq.mp yes) ▸ hy)
    · rw [List.filter_cons_of_neg (by simpa using eq)]
      exact ih single ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

theorem chosen (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (pc : s.pc = pcAt "复原") (mem : a ∈ d.ns) :
    ∃ z ∈ "远方" :: boardNames, Chosen g s a z := by
  have card : CastStage.card g (d.given g) a ∈ Invariant.items s.now "roster" := by
    rw [Invariant.items,configured dec init prev (k := "roster") (by decide)]
    exact List.mem_map_of_mem mem
  by_cases hand : a = "手下"
  · subst a
    obtain ⟨z,inside,read⟩ := Ledger.reachable_henchman init.1 prev (.inr pc)
      ((on_list dec init prev _).mpr ((CastWire.reordered dec).subset mem))
    exact ⟨z,List.mem_cons_of_mem _ inside,read⟩
  · unfold CastStage.card at card
    dsimp only at card
    obtain ⟨_,z,legal,zone⟩ := ((Ledger.reachable_roster init.1 prev).start _ _ _ _ card).resolve_left
      (fun eq => hand (V.key.inj eq.1).2)
    refine ⟨z,legal,?_⟩
    simp only [Chosen,hand,↓reduceIte]
    cases pos : g.roster.board.lookup a <;> simp [hand,pos] at zone
    exact congrArg some zone

def arg := (v "条件卡").first
def kept := Casting.keep "初卡" roster castT ((v "初卡").first.eq arg)

theorem filtered (data : Fields snap r g d) (nd : d.ns.Nodup) (mem : a ∈ d.ns)
    (row : V) (ctx : Row) :
    eval lib snap (("条件卡",V.pair (.key "卡" a) row)::ctx) kept =
      .ok (.many .seq castT [CastStage.card g (d.given g) a]) := by
  have same : [CastStage.card g (d.given g) a] =
      (d.ns.filter (· == a)).map (CastStage.card g (d.given g)) := by rw [unique_row nd mem];rfl
  rw [same,kept,Casting.keep,List.map_eq_flatMap]
  have expand : (d.ns.filter (· == a)).flatMap (fun x => [CastStage.card g (d.given g) x]) =
      d.ns.flatMap (fun x => if x == a then [CastStage.card g (d.given g) x] else []) := by
    generalize d.ns = ns
    induction ns with
    | nil => rfl
    | cons x xs ih => by_cases e : x = a <;> simp [List.filter_cons,e,ih]
  rw [expand]
  apply flat_rows (field_now data.roster)
  intro x _ prev
  by_cases same : x = a
  · subst x
    refine ⟨(CastStage.card g (d.given g) a).ty,?_⟩
    simp [arg,E.eq,E.first,v,eval,List.lookup_cons,need,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure,E.one,CastStage.card]
    <;> rfl
  · refine ⟨castT,?_⟩
    simp [arg,E.eq,E.first,v,eval,List.lookup_cons,need,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure,E.empty,CastStage.card,same]

theorem origin (data : Fields snap r g d) (nd : d.ns.Nodup) (mem : a ∈ d.ns)
    (hidden : a ≠ "临时工？") (hand : snap.now.lookup "henchman" = s.now.lookup "henchman")
    (whereAt : Chosen g s a z) (row : V) (ctx : Row) :
    eval lib snap (("条件卡",V.pair (.key "卡" a) row)::ctx) (Round.atStart arg) =
      .ok (.key "区域" z) := by
  have read := filtered (lib := lib) data nd mem row ctx
  unfold kept at read
  unfold Chosen at whereAt
  split at whereAt
  · rename_i eq
    subst a
    simp [Round.atStart,arg,Casting.get,Casting.card,area,E.key,E.first,E.eq,v,eval.eq_6,eval.eq_5,
      eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,field_now (hand.trans whereAt),need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  · rename_i other
    rw [Round.atStart]
    simp only [eval.eq_6,Casting.get,eval.eq_5,eval.eq_8,read]
    simp [arg,CastStage.card,Casting.card,area,E.key,E.first,E.second,E.eq,v,castOrigin,eval.eq_6,
      eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,Unary.apply,hidden,other,whereAt]

end InitialZone

end Joint.ModuleSupport.Delta
