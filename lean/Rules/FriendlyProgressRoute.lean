import Rules.FriendlyReview
import Space.SafetyCases
import Rules.Fixed
import Rules.ProgressMove

namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting

def applies (lib : Library) (s : Snapshot) (env : Row) (r : E × Machine.Exit) :=
  yes (eval lib s env r.1)

theorem and_left {lib s env a x} (b : E)
    (run : eval lib s env a = .ok (.b x)) :
    eval lib s env (both (no a) b) = if x then .ok (.b false) else eval lib s env b := by
  rw [both,no,eval.eq_6,eval.eq_4,run]
  cases x
  · rfl
  · rw [E.b,eval.eq_1]; rfl

theorem unique_first (xs : List (E × String)) (last : String) (lib : Library) (s : Snapshot) (env : Row)
    (ok : ∀ r ∈ firstRoute xs last, ∃ b, eval lib s env r.1 = .ok (.b b)) :
    ∃ g k, (firstRoute xs last).filter (applies lib s env) = [(g,Flow.jump k)] := by
  induction xs with
  | nil =>
    refine ⟨.b true,last,?_⟩
    simp [firstRoute,Flow.next,applies,E.b,eval.eq_1,yes,Pure.pure,Except.pure]
  | cons head xs ih =>
    obtain ⟨g,k⟩ := head
    obtain ⟨b,h⟩ := ok (g,Flow.jump k) (by rw [firstRoute]; simp)
    change eval lib s env g = _ at h
    cases b
    · have all : ∀ r ∈ firstRoute xs last, ∃ b, eval lib s env r.1 = .ok (.b b) := by
        rintro ⟨p,d⟩ hp
        obtain ⟨b,v⟩ := ok (both (no g) p,d)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(p,d),hp,rfl⟩))
        exact ⟨b,(and_left p h).symm.trans v⟩
      obtain ⟨p,d,w⟩ := ih all
      refine ⟨both (no g) p,d,?_⟩
      unfold applies at *
      unfold yes at w
      simp [firstRoute,List.filter_map,Function.comp_def,and_left _ h,h,yes,w]
    · refine ⟨g,k,?_⟩
      simp [firstRoute,List.filter_map,applies,and_left _ h,h,yes]

theorem connect_first {p s n xs last} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (branch : n.effect.exits = firstRoute xs last) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have ok : ∀ r ∈ firstRoute xs last,
      ∃ b, eval p.library (restrict p.schema n.point (snapshot s)) env r.1 = .ok (.b b) := by
    rintro ⟨g,d⟩ m
    rw [← branch] at m
    obtain ⟨v,run,typed⟩ := checked_eval checked full fit (checked.exits.2 g d m).1
    obtain ⟨b,rfl⟩ := typed_bit typed
    exact ⟨b,run⟩
  obtain ⟨g,k,selected⟩ := unique_first xs last _ _ _ ok
  refine ⟨g,Flow.jump k,?_,trivial⟩
  rw [exits,branch]
  exact selected

theorem decided_three {p s k a b c g h} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s))
    (rows : p.nodes.filter (·.key == k) = [a,b,c] ∨ p.nodes.filter (·.key == k) = [b,c,a])
    (points : b.point = a.point ∧ c.point = a.point)
    (guardsEq : a.guard = g ∧ b.guard = both (no g) (no h) ∧ c.guard = both (no g) h) :
    Decided p s k := by
  have typed : ∀ n ∈ [a,b,c], Returns
      (eval p.library (restrict p.schema n.point (snapshot s)) [] n.guard) .bit := by
    intro n m
    have member : n ∈ p.nodes.filter (·.key == k) := by
      rcases rows with r|r <;> rw [r]
      · exact m
      · simp at m; rcases m with rfl|rfl|rfl <;> simp
    obtain ⟨_,check⟩ := verify_checked verified (List.mem_filter.mp member).1
    exact checked_eval check full (vacuous _) check.guard
  obtain ⟨v,x,typ⟩ := typed a (by simp)
  obtain ⟨u,rfl⟩ := typed_bit typ
  rw [guardsEq.1] at x
  have bTest := and_left (no h) x
  have cTest := and_left h x
  unfold Decided guards
  cases u
  · obtain ⟨w,y,q⟩ := typed c (by simp)
    obtain ⟨e,rfl⟩ := typed_bit q
    rw [points.2,guardsEq.2.2,cTest,if_neg (by decide)] at y
    have z : eval p.library (restrict p.schema a.point (snapshot s)) [] (no h) =
        .ok (.b (!e)) := by rw [no,eval.eq_4,y]; rfl
    rcases rows with r|r <;> cases e <;>
      simp [r,points.1,points.2,guardsEq.1,guardsEq.2.1,guardsEq.2.2,bTest,cTest,x,y,z,yes]
  · rcases rows with r|r <;>
      simp [r,points.1,points.2,guardsEq.1,guardsEq.2.1,guardsEq.2.2,bTest,cTest,x,yes]

theorem extracted {lib ds d s env key arg r}
    (site : locate key lib = some (d,ds))
    (run : eval lib s env (.call key arg) = .ok r) :
    ∃ v, eval lib s env arg = .ok v ∧ eval ds s [(d.arg,v)] d.body = .ok r := by
  rw [eval.eq_9] at run
  obtain ⟨v,ev,z⟩ := ok_bind run
  split at z <;> rename_i hLoc <;> rw [site] at hLoc <;> cases hLoc
  exact ⟨v,ev,z⟩

def positiveAt (lib : Library) (s : Snapshot) (env : Row) (term : E) :=
  ∀ t, eval lib s env term ≠ .ok (.many .seq t [])

theorem oneAt {lib s env x} : positiveAt lib s env (.one .seq x) := by
  intro t h
  rw [E.one,eval.eq_4] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h

theorem leftAt {lib s env x y} (pos : positiveAt lib s env x) :
    positiveAt lib s env (E.cat x y) := by
  intro t h
  rw [E.cat,eval.eq_5] at h
  obtain ⟨a,r,k⟩ := ok_bind h
  obtain ⟨b,_,app⟩ := ok_bind k
  cases a <;> try contradiction
  case many kind ty xs =>
    cases b <;> try contradiction
    cases kind with
    | seq =>
      cases xs
      · exact pos _ r
      · cases app
    | bag | set => cases app

theorem ifAt {lib s env g x y} (a : positiveAt lib s env x)
    (b : positiveAt lib s env y) : positiveAt lib s env (.cond g x y) := by
  intro u h
  rw [eval.eq_6] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  split at h <;> try contradiction
  split at h
  · exact a _ h
  · exact b _ h

theorem sixPositive (s : Snapshot) : Positive Round.program.library s (expr "G7.第六阶段") := by
  intro t h
  obtain ⟨v,_,run⟩ := extracted raw_site h
  exact leftAt oneAt (y := treeMenu.cat (menu (regular Round.leader)))
    (lib := rawLib) (s := s) (env := [("_单位",v)]) (x := Round.endOption) t run

theorem reply_site : locate "G7.回应" Round.program.library =
    some (pureDef "G7.回应" (seqT Round.optionT) response,rest Round.program.library "G7.回应") := by rfl

theorem replyPositive (s : Snapshot) : Positive Round.program.library s (expr "G7.回应") := by
  intro t h
  obtain ⟨v,_,run⟩ := extracted reply_site h
  have p : positiveAt (rest Round.program.library "G7.回应") s [("_单位",v)] response := by
    intro ty fail
    rw [response,eval.eq_7] at fail
    obtain ⟨flags,_,z⟩ := ok_bind fail
    exact (show positiveAt _ _ _ _ from ifAt oneAt (ifAt oneAt (leftAt oneAt))) ty z
  exact p _ run

end Rule.Friendly.Evidence
