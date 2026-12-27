import Rules.FriendlyProgressIncoming
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

def candidates (k : String) (n : Node) := (n.effect.exits.filter (reaches k)).map Prod.fst

theorem guarded {s u k n g} (entry : Entered s u k n)
    (only : candidates k n = [g]) :
    eval program.library (atPoint s n.point) [] g = .ok (.b true) := by
  obtain ⟨term,d,mem,found,run⟩ := entry.took
  have h : term ∈ candidates k n :=
    List.mem_map.mpr ⟨(term,d),List.mem_filter.mpr ⟨mem,found⟩,rfl⟩
  rw [only,List.mem_singleton] at h
  rwa [← h]

theorem unnot {lib s env g b}
    (h : eval lib s env (no g) = .ok (.b b)) : eval lib s env g = .ok (.b (!b)) := by
  rw [no,eval.eq_4] at h
  obtain ⟨x,e,v⟩ := ok_bind h
  cases x <;> cases v
  simpa using e

theorem and_yes {lib s env x y}
    (h : eval lib s env (both x y) = .ok (.b true)) :
    eval lib s env x = .ok (.b true) ∧ eval lib s env y = .ok (.b true) := by
  rw [both,eval.eq_6] at h
  obtain ⟨x,a,b⟩ := ok_bind h
  split at b <;> try contradiction
  split at b
  · rename_i ok
    rw [ok] at a
    exact ⟨a,b⟩
  · rw [E.b,eval.eq_1] at b
    cases b

theorem open_inner {s u} (entry : Entered s u "妹妹内调" (slot 9)) :
    Positive program.library (atPoint u 205) visibleMenu := by
  have hit := guarded entry (g := both (explicit "妹妹") (no (empty visibleMenu))) rfl
  have pos := nonempty_guard (x := visibleMenu) (lib := program.library) (s := atPoint s 227)
      (congrArg yes (and_yes hit).2)
  have a := frame9 entry (pt := 205) (by decide)
  intro t h
  exact pos t ((sameEval a (sameAll a safeHelpers) safeVisible).trans h)

theorem sister_progress {c first s} (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "妹妹内调") :
    Progress program s := by
  have full := (Invariant.reachable_layout init reachable).1
  obtain ⟨t,_,_,entry⟩ := previous verified init reachable pc (by decide) into10 rfl
  apply pick_one (n := slot 10) verified full pc rfl rfl
  · exact fun _ => usable_select (who := ownerGroup) (x := visibleMenu) rfl
      positive_one (open_inner entry)
  · exact fun a => direct_connections verified full a.1 rfl

theorem proceed {s u} (entry : Entered s u "友好续行" (slot 8)) :
    eval program.library (atPoint s 204) [] otherwiseDone = .ok (.b false) :=
  unnot (guarded entry (g := no otherwiseDone) rfl)

theorem changed8 (field : String) (read : field ∈ inspected) (diff : field ≠ "friendUses") :
    field ∉ ((slot 8).effect.pre ++ (slot 8).effect.patch).map Prod.fst := by
  let keys := ((slot 8).effect.pre ++ (slot 8).effect.patch).map Prod.fst
  have check : inspected.all (fun k => k == "friendUses" || !keys.contains k) := by decide +kernel
  have h := List.all_eq_true.mp check field read
  simpa [diff,keys] using h

theorem frame8 {s u} (entry : Entered s u "友好续行" (slot 8)) :
    agree (atPoint s 204) (atPoint u 227) := by
  intro field read
  obtain ⟨n,l,hit,run,env,bound⟩ := entry.wrote
  rw [exposes_at (by decide) read,exposes_at (by decide) read]
  symm
  by_cases fkey : field = "friendUses"
  · subst field
    have written : ("friendUses",E.cond otherwiseDone nextUses (f "friendUses")) ∈ n.node.effect.patch :=
      by rw [hit]; exact List.mem_iff_getElem?.mpr ⟨6,rfl⟩
    obtain ⟨v,e,m⟩ := simple_lookup run bound (by rw [hit]; rfl) written
    rw [hit,env] at e
    change eval program.library (atPoint s 204) []
      (.cond otherwiseDone nextUses (f "friendUses")) = .ok v at e
    rw [eval.eq_6,proceed entry] at e
    change eval program.library (atPoint s 204) [] (f "friendUses") = .ok v at e
    rw [f,eval.eq_3,readAt,exposes_at (by decide) read] at e
    exact m.trans (need_hit e).symm
  · exact untouched run (by rw [hit]; exact changed8 _ read fkey)

def earlierFalse (xs : List E) := xs.foldr (fun g e => both (no g) e) (.b true)
theorem last_if {lib s env last} (xs : List E)
    (any : eval lib s env (someOf (xs ++ [last])) = .ok (.b true))
    (earlier : eval lib s env (earlierFalse xs) = .ok (.b true)) :
    eval lib s env last = .ok (.b true) := by
  induction xs with
  | nil =>
    change eval lib s env (.cond last (.b true) (.b false)) = _ at any
    rw [eval.eq_6] at any
    obtain ⟨_,v,x⟩ := ok_bind any
    split at x <;> try contradiction
    split at x
    · rename_i a
      rwa [a] at v
    · rw [E.b,eval.eq_1] at x
      cases x
  | cons g xs ih =>
    obtain ⟨neg,tail⟩ := and_yes (x := no g) (y := earlierFalse xs) earlier
    apply ih _ tail
    change eval lib s env (.cond g (.b true) (someOf (xs ++ [last]))) = _ at any
    rw [eval.eq_6,unnot neg] at any
    exact any

theorem open_publish {s t u} (entered : Entered s t "友好续行" (slot 8))
    (out : Entered t u "公开异规" (slot 9)) :
    Positive program.library (atPoint u 208) publishMenu := by
  let earlier := tailRules.dropLast.map Prod.fst
  have hit := guarded out (g := earlierFalse earlier) rfl
  have preserve := frame8 entered
  have any := (sameEval (env := []) preserve (sameAll preserve safeHelpers) safeTail).symm.trans
    (proceed entered)
  have all : eval program.library (atPoint t 227) [] (someOf (tailRules.map Prod.fst)) =
      .ok (.b true) := unnot (g := someOf (tailRules.map Prod.fst)) any
  have last := last_if (last := both (explicit "情报商") (no (empty othersX))) earlier all hit
  have pos := nonempty_guard (x := othersX) (lib := program.library) (s := atPoint t 227)
    (congrArg yes (and_yes last).2)
  have a := frame9 out (pt := 208) (by decide)
  have cast : Positive program.library (atPoint t 227) publishMenu :=
    Deal.Evidence.positive_collect pos
  intro ty h
  exact cast ty ((sameEval a (sameAll a safeHelpers) safePublish).trans h)

theorem publish_progress {c first s} (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "公开异规") :
    Progress program s := by
  have full := (Invariant.reachable_layout init reachable).1
  obtain ⟨t,prior,prev,entry⟩ := previous verified init reachable pc (by decide) into12 rfl
  change t.pc = pcAt "友好续行" at prev
  obtain ⟨_,_,_,start⟩ := previous verified init prior prev (by decide) into9 rfl
  apply pick_one (n := slot 12) verified full pc rfl rfl
  · exact fun _ => usable_select (who := History.author) (x := publishMenu) rfl
      (strong_usable rfl) (open_publish start entry)
  · exact fun a => direct_connections verified full a.1 rfl

def extraKeys := ["妹妹内调","忍者替换","公开异规"]

theorem reachable_extra {c first s k} (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ extraKeys) : Progress program s := by
  simp only [extraKeys,List.mem_cons,List.not_mem_nil,or_false] at keys
  rcases keys with rfl|rfl|rfl
  · exact sister_progress verified init reachable pc
  · exact ninja_progress verified init reachable pc
  · exact publish_progress verified init reachable pc

end Rule.Friendly.Evidence
