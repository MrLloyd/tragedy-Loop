import Protagonist.ModuleLetterVictory

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

variable {xs : List String} {stop : Bool} {k : String}

def bOwners :=
  let b := keep "字母席" Finale.indexed (.pair Deal.seatT .nat)
    ((Finale.letterOf (v "字母席")).eq (txt "B"))
  fieldsOf "获胜" b Deal.seatT

theorem LetterFields.atB (f : LetterFields g xs snap) (env : Row) :
    eval Round.program.library snap env bOwners = .ok (seatsOf (forLetter xs "B")) := by
  refine project (keep_eval (by decide) at_indexed ?_ (by intros;rfl)) _
  intro z _ prev
  let ctx := ("字母席",cell z)::("累计.字母席",V.many .seq (.pair Deal.seatT .nat) prev)::env
  have arg : eval Round.program.library snap ctx (v "字母席") = .ok (atSeat z.1 z.2) := by
    rw [v,eval.eq_2];rfl
  exact test_eq (letter_of arg f.draw)

theorem listLink : Ledger.Friend.ListLink Round.program.library :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem LetterFields.response (f : LetterFields g xs snap)
    (b : Real.Board s g d t.now p snap)
    (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t)
    (roster : snap.now.lookup "roster" = t.now.lookup "roster")
    (vacant : snap.now.lookup "winners" = some (seatsOf []))
    {phase wins} (stage : snap.now.lookup "phase" = some (.key "文本" phase))
    (run : eval Round.program.library snap env Friendly.lockedB = .ok wins)
    (nonempty : wins ≠ seatsOf []) {vs}
    (contacts : eval Round.program.library snap env Friendly.contacts = .ok (.many .seq cardT vs))
    (record : w.lookup "沟通" = some (.many .seq cardT vs)) :
    phase = "6" ∧ LockedAt g xs (off s g d p) w phase wins := by
  rcases or_cond run with ⟨guard,yes⟩|⟨_,prev⟩
  · have after := (checked_both guard).2
    obtain ⟨side,e⟩ := checked_both after
    obtain ⟨at6,e⟩ := checked_both e
    obtain ⟨enough,e⟩ := checked_both e
    have clear := (checked_both e).1
    rw [test_eq (field_now stage)] at at6
    have eq := beq_iff_eq.mp (V.b.inj (Except.ok.inj at6))
    subst phase
    rw [b.owns] at side
    have e := negate (halt dec init reach b roster listLink env)
    change eval _ _ _ (no cardOff) = _ at clear
    rw [e] at clear
    have names := f.atB env
    change eval _ _ _ bOwners = _ at yes
    rw [names] at yes
    refine ⟨rfl,.inl rfl,V.b.inj (Except.ok.inj side),by simpa using V.b.inj (Except.ok.inj clear),(Except.ok.inj yes).symm,?_⟩
    change 6 ≤ (Invariant.items w "沟通").length
    rw [Invariant.items,record]
    exact some_marks contacts rfl enough
  · rw [field_now vacant] at prev
    exact False.elim (nonempty (Except.ok.inj prev).symm)

end Joint.ModuleSupport.Letters
