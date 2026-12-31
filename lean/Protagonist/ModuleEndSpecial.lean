import Protagonist.ModuleEndOrigin

/-! 神灵与转校生在轮初可以尚未登场，须直接由正式制作的初区校验反查。
    手下与其他在场角色不能使用这一捷径。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {v : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace InitialZone
variable {z : String} {snap : Snapshot} {lib : Library} {α : Type}

def alone (xs : List V) (z : String) : Bool :=
  match xs with
  | [.key "区域" k] => k == z
  | _ => false

def fixed (x : V) : Bool :=
  match x with
  | .pair (.key _ a) (.pair (.many _ _ zs) _) =>
    (a != "神灵" || alone zs "神社") && (a != "转校生" || alone zs "学校")
  | _ => false

theorem fixed_all : (Rule.Progress.items Constants.characters).all fixed = true := by decide +kernel

theorem marked (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (mem : a ∈ d.ns) (notHand : a ≠ "手下") (zone : Chosen g s a z) :
    (a = "神灵" → z = "神社") ∧ (a = "转校生" → z = "学校") := by
  have check := Ledger.checked_cast (cast dec init).legal
  rw [castOK,eval.eq_7] at check
  obtain ⟨_,_,proof⟩ := ok_bind check
  have starts := checked_each proof _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  obtain ⟨_,_,rows,each⟩ := all_witness starts
  have read : (validView (CastWire.expected r g d)).now.lookup "roster" =
      some (.many .seq castT (d.ns.map (CastStage.card g (d.given g)))) :=
    (visible_lookup (show grant Casting.schema 0 .now "roster" = some (seqT castT)
      by decide +kernel) _).trans rfl
  rw [roster,field_now read] at rows
  cases rows
  obtain ⟨_,_,item,_,univ,member,seen⟩ := any_witness (each _ (List.mem_map_of_mem mem))
  rw [eval.eq_1] at univ
  cases univ
  have valid := List.all_eq_true.mp fixed_all _ member
  obtain ⟨name,place⟩ := checked_both seen
  clear member
  unfold fixed at valid
  split at valid <;> try contradiction
  rename_i sort c kind ty xs rest
  simp [CastStage.card,v,E.first,E.eq,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need,
    Unary.apply,Binary.apply,Bind.bind,Except.bind] at name
  obtain ⟨rfl,key⟩ := name
  subst c
  rw [Chosen,if_neg notHand] at zone
  simp [CastStage.card,castOrigin,v,charStarts,Casting.card,area,E.key,E.first,E.second,E.eq,
    eval.eq_6,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,need,Bind.bind,
    Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,notHand,zone,E.has,Casting.get] at place
  constructor <;> intro eq <;> subst a <;> simp at valid
  all_goals unfold alone at valid;split at valid <;> try contradiction
  all_goals simp_all only [beq_iff_eq,List.mem_singleton,V.key.injEq,true_and]

theorem kept_hand : Round.program.nodes.all (fun n => n.key == "手下初区" || stableField n "henchman") := by
  decide +kernel

theorem hand_unchanged (h : During root a t s u pre b tail xs)
    (init : Start q (d.json r g) root) : t.now.lookup "henchman" = s.now.lookup "henchman" := by
  obtain ⟨_,_,_,_,_,_,leg,_⟩ := h.step.used init.1 h.prev
  have same : ∀ {x y l n env g out}, Transit x y l n env g out → x.pc ≠ pcAt "手下初区" →
      y.now.lookup "henchman" = x.now.lookup "henchman" := by
    intro x y l n env g out tr late
    have test := List.all_eq_true.mp kept_hand _ tr.mem
    rw [Bool.or_eq_true,beq_iff_eq] at test
    exact tr.unchanged (test.resolve_left (fun eq => late (tr.pc.trans (congrArg pcAt eq))))
  have start := same leg (by rw [h.beginAt];decide)
  obtain ⟨_,edge⟩ := h.step.real
  have prev := Reach.extend h.prev edge
  have course := h.course
  clear h
  induction course with
  | nil => exact start
  | next progress hop inside _ ih =>
    obtain ⟨_,_,_,_,_,_,tr,_⟩ := hop.used init.1 (progress.trace.after prev)
    obtain ⟨k,pc,late⟩ := inside
    exact (same tr (fun eq => late ((same_pc (pc.symm.trans eq)).symm ▸
      (by decide : "手下初区" ∈ StartRound.outside)))).trans ih

end InitialZone

end Joint.ModuleSupport.Delta
