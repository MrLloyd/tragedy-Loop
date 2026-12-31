import Protagonist.ModuleLetterLottery
import Protagonist.ModuleMarkerUpdate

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
def lockLib := after Round.program.library "LL.验锁"
def nowLib := after lockLib "LL.当前背叛"

theorem now_key : Linked lockLib "LL.当前背叛" "_单位" (Finale.excludedAt Round.eligibilityData) :=
  ⟨_,_,rfl,rfl,rfl⟩

theorem roster_link : Ledger.Friend.ListLink nowLib :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem call_read {arg value} (read : eval Round.program.library snap env arg = .ok value) :
    eval Round.program.library snap env (.call "LL.验锁" arg) =
      eval lockLib snap [("阶段名",value)] (Round.lockAt (v "阶段名")) := by
  obtain ⟨node,rest,hit,field,body⟩ := win_link
  rw [eval.eq_9,read,lockLib,after,hit,← body,← field]
  rfl

def nowOff (snap : Snapshot) (stop : Bool) :=
  eval nowLib snap [("_单位",.b true)] (Finale.suppressedAt Round.eligibilityData) = .ok (.b stop)

theorem freshOff (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (b : Real.Board s g d t.now p snap)
    (roster : snap.now.lookup "roster" = t.now.lookup "roster") :
    nowOff snap (off s g d p) :=
  tail_suppression dec init reach b roster roster_link _

theorem LetterFields.excluded_now (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (saved : nowOff snap stop) (env : Row) :
    eval lockLib snap env (expr "LL.当前背叛") = .ok (seatsOf (excluded g.p.x xs stop)) := by
  rw [unit_call now_key]
  exact f.exclusions cast (src := Round.eligibilityData) saved

def winSeats (k : String) :=
  let r := v "验席"
  fieldsOf "胜者" (keep "验席" Finale.indexed (.pair Deal.seatT .nat)
    (both ((Finale.letterOf r).eq (txt k)) ((expr "LL.当前背叛").has r.first))) Deal.seatT

theorem LetterFields.found (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (saved : nowOff snap stop) (env : Row) (k : String) :
    eval lockLib snap env (winSeats k) = .ok (seatsOf (atLock g.p.x xs stop k)) := by
  refine project (keep_eval (by decide) at_indexed ?_ (by intros;rfl)) _
  intro z _ prev
  let ctx := ("验席",cell z)::("累计.验席",V.many .seq (.pair Deal.seatT .nat) prev)::env
  have arg : eval lockLib snap ctx (v "验席") = .ok (atSeat z.1 z.2) := by rw [v,eval.eq_2];rfl
  have seat : eval lockLib snap ctx (v "验席").first = .ok (.key "席" z.1) := by
    rw [E.first,eval.eq_4,arg];rfl
  exact Real.and_eval (test_eq (letter_of arg f.draw)) (seat_in (f.excluded_now cast saved _) seat)

theorem seats_inj {a b : List String} (h : seatsOf a = seatsOf b) : a = b :=
  (List.map_inj_right (fun _ _ e => (V.key.inj e).2)).mp (V.many.inj h).2.2

theorem some_marks {src : E} {n : Nat} {marks : V} (list : eval lib snap env src = .ok marks)
    {u t vs} (eq : marks = .many u t vs)
    (enough : eval lib snap env (Casting.le (.n n) src.size) = .ok (.b true)) : n ≤ vs.length := by
  rw [Casting.le,E.n,E.size,eval.eq_5,eval.eq_1,eval.eq_4,list,eq] at enough
  exact of_decide_eq_true (V.b.inj (Except.ok.inj enough))

theorem LetterFields.immediate (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (saved : nowOff snap stop) {mark : String} {threshold : Nat} {wins : V}
    (vacant : snap.now.lookup "winners" = some (seatsOf []))
    (run : eval lockLib snap env (Round.winning k threshold mark) = .ok wins)
    (nonempty : wins ≠ seatsOf []) :
    ruleOff g.p.x k = true ∧ stop = false ∧ wins = seatsOf (forLetter xs k) ∧
    threshold ≤ (Invariant.items snap.now mark).length := by
  rcases or_cond run with ⟨yes,read⟩|⟨_,same⟩
  · have act := f.found cast saved env k
    rw [in_lock] at act
    change eval lockLib snap env (winSeats k) = .ok wins at read
    rw [read] at act
    split at act
    · rename_i hit
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hit
      refine ⟨hit.1,hit.2,Except.ok.inj act,?_⟩
      have en := (checked_both yes).2
      cases e : snap.now.lookup mark with
      | none =>
        rw [Casting.le,E.n,E.size,eval.eq_5,eval.eq_1,eval.eq_4,Casting.f,eval.eq_3,readAt,e] at en
        contradiction
      | some val =>
        cases val <;> rw [Casting.le,E.n,E.size,eval.eq_5,eval.eq_1,eval.eq_4,field_now e] at en <;>
          try contradiction
        rw [Invariant.items,e]
        exact of_decide_eq_true (V.b.inj (Except.ok.inj en))
    · exact False.elim (nonempty (Except.ok.inj act))
  · rw [field_now vacant] at same
    exact False.elim (nonempty (Except.ok.inj same).symm)

def which (phase : String) := if phase == "6" then "B" else "A"
def marker (phase : String) := if phase == "6" then "沟通" else "死亡"
def needed (phase : String) := if phase == "6" then 6 else 5

structure LockedAt (g : Input) (xs : List String) (stop : Bool)
    (w : Row) (phase : String) (wins : V) : Prop where
  phaseOK : phase = "6" ∨ phase = "9"
  side : ruleOff g.p.x (which phase) = true
  notOff : stop = false
  names : wins = seatsOf (forLetter xs (which phase))
  count : needed phase ≤ (Invariant.items w (marker phase)).length

theorem LetterFields.lock_now (f : LetterFields g xs snap) (cast : Real.Cast s g d)
    (saved : nowOff snap stop) {wins : V} {phase : String} {arg : E}
    (read : eval Round.program.library snap env arg = .ok (.key "文本" phase))
    (vacant : snap.now.lookup "winners" = some (seatsOf []))
    (run : eval Round.program.library snap env (.call "LL.验锁" arg) = .ok wins)
    (nonempty : wins ≠ seatsOf []) : LockedAt g xs stop snap.now phase wins := by
  rw [call_read read] at run
  let ctx := [("阶段名",V.key "文本" phase)]
  have x : eval lockLib snap ctx (v "阶段名") = .ok (.key "文本" phase) := by rw [v,eval.eq_2];rfl
  rw [Round.lockAt,eval_cond (test_eq x)] at run
  split at run
  · rename_i h
    obtain ⟨side,no,ns,m⟩ := f.immediate cast saved vacant run nonempty
    have eq := beq_iff_eq.mp h
    subst phase
    exact ⟨.inl rfl,side,no,ns,m⟩
  rw [eval_cond (test_eq x)] at run
  split at run
  · rename_i h
    obtain ⟨side,no,ns,m⟩ := f.immediate cast saved vacant run nonempty
    have eq := beq_iff_eq.mp h
    subst phase
    exact ⟨.inr rfl,side,no,ns,m⟩
  rw [field_now vacant] at run
  exact False.elim (nonempty (Except.ok.inj run).symm)

theorem LockedAt.published {c : Context} {u : Row} {phase : String} {ns : List String}
    (lock : LockedAt g xs (off s g d r.prior) u phase (seatsOf ns))
    (cast : Real.Cast s g d) (auth : xs ∈ (Finale.orders.map Prod.snd).filter (authorized c))
    (phaseSeen : r.prior.phase = phase) (ev : r.msg = ("终局",ns))
    (sync : Markers.Sync u r.prior) : Origins.LettersOK c (exactScope s g d) r := by
  have mark : ruleOff g.p.x (which phase) = true := lock.side
  have gone := lock.notOff
  have names := seats_inj lock.names
  have enough := lock.count
  have absent : ¬Origins.Selected (Origins.letters (exactScope s g d) r) := by
    rw [selected cast,gone];decide
  have ticket := (unique_key (List.mem_filter.mp auth).1
    (show which phase = "A" ∨ which phase = "B" by unfold which;split <;> simp)).1
  rw [← names] at ticket
  have see : ((Finale.orders.map Prod.snd).filter (authorized c)).any
      (fun row => notice row (which phase) ns) = true := List.any_eq_true.mpr ⟨_,auth,ticket⟩
  have kind := lock.phaseOK
  rw [Origins.LettersOK]
  split
  · trivial
  rcases kind with rfl | rfl
  · change 6 ≤ (Invariant.items u "沟通").length at enough
    rw [← sync.contact] at enough
    simp only [phaseSeen,ev,which,ruleOff] at see mark ⊢
    simp +decide [notice] at see
    simp +decide [mark,enough,absent,see,notice]
    simpa using mark
  · change 5 ≤ (Invariant.items u "死亡").length at enough
    rw [← sync.death] at enough
    simp only [phaseSeen,ev,which,ruleOff] at see mark ⊢
    simp +decide [notice] at see
    simp +decide [mark,enough,absent,see,notice]
    simpa using mark

end Joint.ModuleSupport.Letters
