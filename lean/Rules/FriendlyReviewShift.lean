import Rules.FriendlyReviewColumns

namespace Rule.Friendly.Evidence.Log
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 7000
set_option maxHeartbeats 850000

/-- 直接在一条历史行上检查的记录，前缀号从零起算。 -/
def entryEvent :=
  let rejected := f "friendRejected"
  let defaultRow := (E.n 0).pair ((Deal.seat "J").pair emptyUse)
  let entry := Casting.get rejected defaultRow
  E.cond (both (present rejected) (entry.first.eq (v "前缀号")))
    (.un .just entry.second) (.lit (.null candidateT))

def direct := (Stock.meter.pair (conditions false item)).pair entryEvent
def shift : E → E
  | .field .now k => rowField true k
  | .field w k => .field w k
  | .lit x => .lit x
  | .var k => .var k
  | .call k x => .call k (shift x)
  | .un o x => .un o (shift x)
  | .bin o x y => .bin o (shift x) (shift y)
  | .cond c x y => .cond (shift c) (shift x) (shift y)
  | .bind k x y => .bind k (shift x) (shift y)
  | .fold i a xs z b => .fold i a (shift xs) (shift z) (shift b)
def honest : E → Bool
  | .field .now k => sections.contains k
  | .lit _ => true
  | .var k => k == "前缀号" || usedVars.contains k
  | .bind k x y => usedVars.contains k && honest x && honest y
  | .fold i a xs z b =>
      usedVars.contains i && usedVars.contains a && honest xs && honest z && honest b
  | .un _ x => honest x
  | .bin _ x y => honest x && honest y
  | .cond c x y => honest c && honest x && honest y
  | _ => false
theorem audited : honest direct ∧ shift direct = priorRow item := ⟨by decide +kernel,by rfl⟩

structure Aligned (s t : Snapshot) (env alt : Row) (i : Nat) : Prop where
  typed : Readable program.schema 200 s
  old : s.past[i]? = some t.now
  cols : ∀ k ∈ sections, Column s env k
  index : env.lookup "前缀号" = some (.n i)
  vars : ∀ k ∈ "前缀号" :: usedVars, env.lookup k = alt.lookup k

theorem Aligned.more {s t env alt i} (aligned : Aligned s t env alt i)
    {k} (inSet : k ∈ usedVars) (a : V) : Aligned s t ((k,a)::env) ((k,a)::alt) i := by
  have disjoint : ∀ name ∈ usedVars, name ≠ "前缀号" ∧ ∀ field ∈ sections,
      name ≠ "历史." ++ field := by decide +kernel
  obtain ⟨id,fresh⟩ := disjoint _ inSet
  refine ⟨aligned.typed,aligned.old,?_,?_,?_⟩
  · intro field m
    obtain ⟨ty,xs,lookup,len,atRow⟩ := aligned.cols _ m
    refine ⟨ty,xs,?_,len,atRow⟩
    rw [List.lookup_cons,show ("历史." ++ field == k) = false by simp [(fresh _ m).symm]]
    exact lookup
  · rw [List.lookup_cons,show ("前缀号" == k) = false by simp [id.symm]]
    exact aligned.index
  · intro j m
    simp only [List.lookup_cons,aligned.vars j m]

theorem at_old {s t env alt i lib e} (eq : Aligned s t env alt i) (safe : honest e) :
    eval lib s env (shift e) = eval lib t alt e := by
  induction e generalizing env alt with
  | lit x => rw [shift,eval,eval]
  | field w k =>
    cases w with
    | now =>
      have valid : k ∈ sections := by simpa [honest] using safe
      obtain ⟨v,lookup,e⟩ := atIndex (eq.cols _ valid) eq.typed valid eq.index eq.old lib
      rw [shift,e,eval,readAt,lookup]; rfl
    | _ => cases safe
  | var k =>
    have m : k ∈ "前缀号" :: usedVars := by simpa [honest] using safe
    rw [shift,eval,eval,eq.vars _ m]
  | call _ _ _ => cases safe
  | un op x ih => rw [shift,eval,eval,ih eq safe]
  | bin op x y ih jh =>
    simp only [honest,Bool.and_eq_true] at safe
    rw [shift,eval,eval,ih eq safe.1,jh eq safe.2]
  | cond g a b ih jh kh =>
    simp only [honest,Bool.and_eq_true] at safe
    rw [shift,eval,eval]
    simp only [ih eq safe.1.1,jh eq safe.1.2,kh eq safe.2]
  | bind k x body ih jh =>
    simp only [honest,Bool.and_eq_true,List.contains_iff_mem] at safe
    rw [shift,eval,eval]
    simp only [ih eq safe.1.2,jh (eq.more safe.1.1 _) safe.2]
  | fold name key source start body ih jh kh =>
    simp only [honest,Bool.and_eq_true,List.contains_iff_mem] at safe
    rw [shift,eval,eval]
    simp only [ih eq safe.1.1.2,jh eq safe.1.2,kh ((eq.more safe.1.1.1.2 _).more safe.1.1.1.1 _) safe.2]

end Rule.Friendly.Evidence.Log
