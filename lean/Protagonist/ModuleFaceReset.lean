import Protagonist.ModuleFaceInit

namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Ledger.RoleMap Rule.Event.Evidence Joint.Plot

theorem fields_at (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) : Fields (view 6 t) s g d := by
  have stable := @configured _ _ _ _ _ _ _ _ dec init reach
  constructor
  · rw [window (t := seqT castT) (by decide +kernel)]
    exact stable (k := "roster") (by decide)
  · rw [window (t := .key "模组") (by decide +kernel)]
    exact stable (k := "m") (by decide)
  · rw [window (t := .opt cardT) (by decide +kernel)]
    exact stable (k := "extra.copy") (by decide)
  · rw [window (t := .opt cardT) (by decide +kernel)]
    exact stable (k := "extra.t") (by decide)

def Restored (s : Seed) (g : Input) (d : Digits) (r : Row) :=
  r.lookup "roleMap" = some (.many .seq ordT (d.ns.flatMap (expand s g d)))

theorem restored (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) {j : String}
    (pc : t.pc = pcAt j) (later : j ∉ beforeReset) : Restored s g d t.now := by
  induction reach generalizing j with
  | initial =>
    have name := same_pc (pc.symm.trans (Finale.initial_control init.1).2)
    exact False.elim (later (name.symm ▸ (by decide : "首队长" ∈ beforeReset)))
  | @extend u v l old step ih =>
    obtain ⟨n,env,guard,out,tr⟩ := transit Invariant.installed_verify init.1 old step
    have shape : gateway n.node out = true :=
      List.all_eq_true.mp (List.all_eq_true.mp paths _ tr.mem) (guard,out) tr.entry
    simp only [gateway,tr.jump pc,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',List.contains_iff_mem,Bool.eq_false_iff,later,false_or] at shape
    rcases shape with reset|⟨unblocked,stayed⟩
    · simp only [rewrites,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,
        List.contains_iff_mem] at reset
      obtain ⟨⟨pt,w⟩,no⟩ := reset
      obtain ⟨e,r,run,read⟩ := pre_lookup tr.run (Agree.containsWrite_mem w) (by simpa using no)
      rw [pt] at run
      have fixed := Fields.reloaded (cast dec init) (fields_at dec init old) e
      rw [Restored,read,Except.ok.inj (run.symm.trans fixed)]
    · rw [Restored,tr.unchanged stayed]
      exact ih tr.pc (by simpa using unblocked)

theorem face_at (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) {j : String}
    (pc : t.pc = pcAt j) (later : j ∉ beforeReset) (mem : host a ∈ g.names) :
    ∃ x, (exactScope s g d).read a "0" = some x ∧
      V.pair (.key "卡" a) (pair ((exactScope s g d).face a x)) ∈
        Invariant.items t.now "roleMap" := by
  have h := cast dec init
  have actual := restored dec init reach pc later
  refine ⟨_,h.read mem,?_⟩
  rw [Invariant.items,actual]
  exact h.reload_mem.mpr mem

end Joint.ModuleSupport.Real
