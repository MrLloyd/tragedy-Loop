import Protagonist.ModuleEndFormula

/-! 轮末依据中的亡者分支，包括亲友、巫师和爱丽丝，按同一读点的
    实际身份计算，对应传播表中的逐死者析取。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 21000
set_option maxHeartbeats 1500000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message} {out : V}

def goneRoles := ["亲友","巫师","爱丽丝"]

def anyGone (p : Scope) (b : Panel) :=
  b.dead.map fun a => p.atRole b a (goneRoles.contains ·)

theorem AtEnd.gone_causes (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (run : Rule.eval judgements (view 80 u) unitEnv lost = .ok out) :
    NonEmpty out ↔ Selected (anyGone (exactScope r g d) e.start.post) := by
  let p := exactScope r g d
  let b := e.start.post
  have board := h.board dec init
  obtain ⟨_,read,typed⟩ := board.full "dead" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many typed
  obtain ⟨ys,rfl⟩ := key_rows all
  have same (x : String) : x ∈ ys ↔ x ∈ b.dead := by
    rw [board.sites.dead,Invariant.items,read];simp
  have found {x} (m : x ∈ b.dead) :
      (p.atRole b x (goneRoles.contains ·)).holds "0" = true ↔
      Rule.eval judgements (view 80 u) (("亡者",V.key "卡" x)::unitEnv) lostRole = .ok (.b true) := by
    have present := (board.sites.listed dec init h.reach).2 _ m
    let ctx := ("亡者",V.key "卡" x)::unitEnv
    have arg : Rule.eval judgements (view 80 u) ctx (v "亡者") = .ok (.key "卡" x) := by
      rw [v,Rule.eval.eq_2];rfl
    have known := board.current present (listed dec init present) arg
    have roles : Rule.eval judgements (view 80 u) ctx (klist "身份" goneRoles) =
        .ok (.many .seq roleT (goneRoles.map (V.key "身份"))) := by rw [klist,Rule.eval.eq_1];rfl
    change (p.atRole b x (goneRoles.contains ·)).holds "0" = true ↔
      Rule.eval judgements (view 80 u) ctx ((klist "身份" goneRoles).has (Deal.current (v "亡者"))) = _
    rw [E.has,Death.eval_at_bin _ roles known]
    simp [p,b,Scope.atRole,Scope.slot,(cast dec init).read present,Binary.apply]
  constructor
  · rintro ⟨item,m⟩
    obtain ⟨mem,role⟩ := (kept (field_now (board.dead.trans read)) dead_free run).mp m
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    have dead := (same _).mp inside
    exact ⟨_,List.mem_map_of_mem dead,(found dead).mpr role⟩
  · rintro ⟨t,mem,holds⟩
    obtain ⟨x,dead,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,(kept (field_now (board.dead.trans read)) dead_free run).mpr
      ⟨List.mem_map_of_mem ((same _).mpr dead),(found dead).mp holds⟩⟩

end Joint.ModuleSupport.Delta
