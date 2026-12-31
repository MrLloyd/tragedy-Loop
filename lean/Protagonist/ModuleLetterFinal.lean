import Protagonist.ModuleLetterRoute
import Protagonist.ModuleDisclosureRead

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}

variable {e : E} {ns : List String} {raw : V} {old : List Message} {m : Message}

theorem called {x} (h : eval lib snap env (Casting.empty e) = .ok (.b x)) :
    ∃ v, eval lib snap env e = .ok v := by
  rw [Casting.empty,E.eq,E.size,eval.eq_5] at h
  obtain ⟨_,z,_⟩ := ok_bind h
  rw [eval.eq_4] at z
  obtain ⟨_,r,_⟩ := ok_bind z
  exact ⟨_,r⟩

theorem announced (read : eval lib snap env (Finale.finishMsg e) = .ok raw)
    (dec : messages raw = .ok old) (mem : m ∈ old) :
    ∃ v, eval lib snap env e = .ok v ∧ v ≠ seatsOf [] ∧
      ∀ ns, v = seatsOf ns → m.args = ns := by
  rcases or_cond read with ⟨_,nil⟩|⟨test,emit⟩
  · rw [Finale.emptyMsgs,E.empty,eval.eq_1] at nil
    cases nil; cases dec; contradiction
  obtain ⟨v,read'⟩ := called test
  refine ⟨_,read',?_,?_⟩
  · intro eq
    rw [eq] at read'
    have emp := empty_from read'
    rw [emp] at test;cases test
  intro ns eq
  subst v
  obtain ⟨_,_,hit,_,key⟩ := Tagged.message dec mem
  obtain ⟨_,_,body⟩ := Notice.one_message emit hit
  have text : eval lib snap env (Finale.texts "胜者名" e) = .ok (words ns) := by
    refine Real.collect_eval (encode:=V.key "席") (out:=V.key "文本") (u:=Deal.seatT)
      (xs:=ns) read' ?_
    intro k _ _
    rw [Deal.text,eval.eq_4,v,eval.eq_2];rfl
  cases Except.ok.inj (text.symm.trans body)
  exact Except.ok.inj (key.symm.trans (text_args ns))

theorem still_set {phase} (phaseRead : snap.now.lookup "phase" = some (.key "文本" phase))
    {prior} (shaped : prior = seatsOf ns) (look : snap.now.lookup "winners" = some prior) (busy : prior ≠ seatsOf [])
    (run : eval Round.program.library snap env Phase.win = .ok wins) : wins = prior := by
  rw [Phase.win,call_read (field_now phaseRead)] at run
  have pass {key num mark} (r : eval lockLib snap [("阶段名",V.key "文本" phase)]
      (Round.winning key num mark) = .ok wins) : wins = prior := by
    rcases or_cond r with ⟨test,_⟩|⟨_,same⟩
    · obtain ⟨_,_,nil⟩ := Finale.Answers.empty_run (checked_both test).1
      rw [field_now look] at nil
      rw [shaped] at nil
      have t := (V.many.inj (Except.ok.inj nil)).2.2
      have emp := List.map_eq_nil_iff.mp t
      exact False.elim (busy (by rw [shaped,emp]))
    rw [field_now look] at same
    exact (Except.ok.inj same).symm
  rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
  · exact pass yes
  rcases or_cond no with ⟨_,yes⟩|⟨_,same⟩
  · exact pass yes
  rw [field_now look] at same
  exact (Except.ok.inj same).symm

theorem sorted_filter (pred : String → Bool) :
    (["0","1","2"].filter pred).mergeSort = ["0","1","2"].filter pred := by
  apply List.mergeSort_of_sorted
  apply List.Pairwise.filter
  decide +kernel

theorem sorted_single (ord : xs ∈ Finale.orders.map Prod.snd)
    (letter : k = "A" ∨ k = "B") :
    (forLetter xs k).mergeSort = forLetter xs k := by
  have all : (Finale.orders.map Prod.snd).all
      (fun row => (forLetter row k).length == 1) = true := by
    rcases letter with rfl|rfl <;> decide +kernel
  have one := beq_iff_eq.mp (List.all_eq_true.mp all _ ord)
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
  rw [eq,List.mergeSort_singleton]

theorem LockedAt.announce {c : Context} {phase}
    (lock : LockedAt g xs (off s g d r.prior) w phase wins)
    (cast : Real.Cast s g d) (auth : xs ∈ (Finale.orders.map Prod.snd).filter (authorized c))
    (phaseSeen : r.prior.phase = phase) (ev : canon ("终局",m.args) = r.msg)
    (line : ∀ ns, wins = seatsOf ns → m.args = ns)
    (sync : Markers.Sync w r.prior) : Origins.LettersOK c (exactScope s g d) r := by
  have text := line _ lock.names
  have rank := sorted_single (List.mem_filter.mp auth).1
    (show which phase = "A" ∨ which phase = "B" by unfold which;split <;> simp)
  have eq : r.msg = ("终局",forLetter xs (which phase)) := by
    rw [← ev,text]
    exact congrArg (fun x => ("终局",x)) rank
  exact LockedAt.published (ns:=forLetter xs (which phase)) (lock.names ▸ lock)
    cast auth phaseSeen eq sync

def ordinaryHit (c : Context) (g : Input) (ns : List String) :=
  ((Finale.orders.map Prod.snd).filter (authorized c)).any fun row =>
    ordinary (ruleOff g.p.x) row == ns

theorem ordinary_yes {c : Context} (cast : Real.Cast s g d)
    (auth : xs ∈ (Finale.orders.map Prod.snd).filter (authorized c))
    (phase : r.prior.phase = "轮末") (same : r.post = r.prior)
    (msg : r.msg = ("终局",qualified g.p.x xs (off s g d r.prior))) :
    Origins.LettersOK c (exactScope s g d) r := by
  have ok := (agree g.p.x (List.mem_filter.mp auth).1).1
  let ns := qualified g.p.x xs (off s g d r.prior)
  let gone := Origins.Selected (Origins.letters (exactScope s g d) r)
  suffices test : (if ns == ["0","1","2"] && !ordinaryHit c g ns then gone
      else ordinaryHit c g ns = true ∧ (if ns == ["0","1","2"] then True else ¬gone)) by
    rw [Origins.LettersOK]
    split
    · trivial
    simp +decide only [msg,phase,same,↓reduceIte]
    exact test
  unfold ns gone
  rw [selected cast]
  cases h : off s g d r.prior with
  | false =>
    have yes : ordinaryHit c g (qualified g.p.x xs false) = true :=
      List.any_eq_true.mpr ⟨_,auth,beq_iff_eq.mpr ok.symm⟩
    simp [yes]
  | true =>
    rw [show qualified g.p.x xs true = ["0","1","2"] from rfl]
    cases ordinaryHit c g ["0","1","2"] <;> simp

end Joint.ModuleSupport.Letters
