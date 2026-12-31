import Protagonist.CastStage
import Rules.AgreeCheck

namespace Joint.CastStage
open Rule Casting SlotValid SlotBridge

theorem tailTests {l s ρ a b}
    (ok : eval l s ρ (both a b) = .ok (.b true)) :
    eval l s ρ b = .ok (.b true) := by
  rcases SlotValid.branch ok with ⟨_,b⟩|⟨_,bad⟩
  · exact b
  · simp [E.b,eval,Pure.pure,Except.pure] at bad

theorem actualCard {r : Row} (valid : Valid r) :
    ∃ z, eval deps (view r) unitRow slots = .ok z ∧
      eval deps (view r) (("槽表",z)::unitRow)
        (allOf "实际获配" baseCards fixedOK) = .ok (.b true) := by
  obtain ⟨z,read,all⟩ := binding (SlotValid.checks valid).2.2
  exact ⟨z,read,firstTest (tailTests (tailTests (tailTests all)))⟩

/-- 以正式复制后的卡取值。实际未获配的例外和复制目标不能代替本人。 -/
theorem local_kept {r t : Row} (valid : Valid r)
    (frame : PartialRead.Extends (view t) (view r))
    {a : V} (present : ∀ z, eval deps (view r) unitRow slots = .ok z →
       ∃ ty xs, eval deps (view r) (("槽表",z)::unitRow) baseCards =
         .ok (.many .seq ty xs) ∧ a ∈ xs) :
    localTest t a = true := by
  obtain ⟨z,read,all⟩ := actualCard valid
  obtain ⟨ty,xs,base,mem⟩ := present z read
  have good := Agree.all_true base all a mem
  unfold localTest
  cases e : eval deps (view t) unitRow slots with
  | error => rfl
  | ok y =>
    have eq := PartialRead.success frame e
    rw [read] at eq
    cases eq
    dsimp only
    split
    · rename_i bad
      have full := PartialRead.success frame bad
      have clash : V.b true = V.b false := Except.ok.inj (good.symm.trans full)
      cases clash
    · rfl

theorem calendar_kept {r t : Row} (valid : Valid r)
    (frame : PartialRead.Extends (view t) (view r)) :
    CastFilter.verdict (view t) "F2.日历" = true := by
  have ok := (CastFilter.allow_iff _).mp (read_kept frame valid)
  exact ok _ (List.mem_map.mpr ⟨validators[9],List.getElem_mem _,rfl⟩)

/-- 原位的低行和高列由同一商余取得。 -/
theorem product_at {α β : Type} {s : Family α} {t : Family β} {x y i}
    (w : (s.prod t).get i = some (x,y)) :
    s.get (i % s.size) = some x ∧ t.get (i / s.size) = some y ∧
    i < s.size * t.size := by
  simp only [Family.prod,Family.weave,Family.map] at w
  split at w
  · contradiction
  · rename_i lt
    cases e : s.get (i % s.size) with
    | none => simp [e] at w
    | some u =>
      simp only [e,Option.bind_eq_bind,Option.bind_some] at w
      split at w
      · obtain ⟨v,hv,h⟩ := Option.map_eq_some'.mp w
        cases h
        exact ⟨rfl,hv,Nat.lt_of_not_ge lt⟩
      · contradiction

theorem weave_at {α β : Type} {s : Family α} {width : Nat}
    {f : α → Family β} {bound : ∀ a, s.describes a → (f a).size ≤ width}
    {y i} (w : (s.weave width f bound).get i = some y) :
    ∃ x, s.get (i % s.size) = some x ∧ (f x).get (i / s.size) = some y ∧
      i / s.size < (f x).size ∧ i < s.size * width := by
  simp only [Family.weave] at w
  split at w
  · contradiction
  · rename_i lt
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some.mp w
    split at h
    · exact ⟨x,hx,h,by assumption,Nat.lt_of_not_ge lt⟩
    · contradiction

theorem kept_at {s ps a c} {cache : Pool s ps a c} {filter : SlotRelation.Input → Nat → Bool}
    {i j} (h : select filter cache.items i = some (some j)) :
    (assemble s ps c a).get i = some j := by
  have m := retained filter cache.items i j h
  rw [cache.correct,original_eq] at m
  exact m

theorem matching_at {rows : Matching.Graph Slot} {stock xs i}
    (bound : i < (Matching.assignments rows stock true).size)
    (e : (Matching.assignments rows stock true).get i = some xs) :
    Matching.Valid rows stock xs ∧ Matching.atIndex true rows stock i = some xs := by
  refine ⟨(Matching.assignment_iff rows stock xs true).mp ⟨i,bound,e⟩,?_⟩
  unfold Matching.assignments at e
  split at e
  · contradiction
  · exact e

theorem split_source {basis : List Slot} {v vs code raw}
    (got : (Make.labels basis (v :: vs)).get code = some raw) :
    ∃ a tail, raw = a :: tail ∧
      (Make.writing basis v).get (code % (Make.writing basis v).size) = some a ∧
      (Make.labels basis vs).get (code / (Make.writing basis v).size) = some tail := by
  simp only [Make.labels,List.map_cons,Family.seq,Family.map] at got
  obtain ⟨⟨a,tail⟩,prod,rfl⟩ := Option.map_eq_some'.mp got
  exact ⟨a,tail,rfl,(product_at prod).1,(product_at prod).2.1⟩

def named (rows : List (String × List Slot)) (xs : List Slot) :=
  (rows.map Prod.fst).zip xs

/-- 原始获配和写法分别给出两个递归地址，子级没有改动原分母。
    共同推论看语义库存，单卡检查取该次写法的真实来源列。 -/
theorem path_kept {observe : Given → Bool} {one : String → Slot → Bool}
    {rows : List (String × List Slot)} {basis stock xs raw i code acc}
    (valid : Matching.Valid (rows.map Prod.snd) stock xs)
    (get : Matching.atIndex true (rows.map Prod.snd) stock i = some xs)
    (spell : (Make.labels basis xs).get code = some raw)
    (ok : ∀ u : Given, u ⊆ acc ++ named rows xs → observe u = true)
    (each : ∀ p ∈ named rows raw, one p.1 p.2 = true) :
    path observe one basis acc rows stock i code = some (named rows raw) := by
  induction rows generalizing stock xs raw i code acc with
  | nil =>
    simp [Matching.atIndex] at get
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := get
    have len := (List.getElem?_eq_some_iff.mp
      (show ([[]] : List (List Slot))[code]? = some raw from spell)).choose
    have zero : code = 0 := by simp at len; exact len
    simp [path,zero,named]
  | cons row rows ih =>
    obtain ⟨a,row⟩ := row
    simp only [List.map_cons,Matching.atIndex,Bind.bind,Option.bind_eq_some] at get
    obtain ⟨v,hv,vs,tail,e⟩ := get
    change some (v :: vs) = some xs at e
    cases e
    obtain ⟨_,rest⟩ := (Matching.head_support true).mp valid
    obtain ⟨w,ws,rfl,hw,more⟩ := split_source spell
    have pass : ∀ u : Given, u ⊆ ((a,v)::acc) ++ named rows vs → observe u = true := by
      intro u hu
      apply ok
      intro x hx
      have m := hu hx
      simp only [named,List.map_cons,List.zip_cons_cons,List.mem_append,List.mem_cons] at m ⊢
      rcases m with (hit|seen)|later
      · exact .inr (.inl hit)
      · exact .inl seen
      · exact .inr (.inr later)
    have now := pass ((a,v)::acc) (List.subset_append_left ..)
    have atHead := each (a,w) (by simp [named])
    have later := ih rest tail more pass
      (fun p hp => each p (by simp [named] at hp ⊢; exact Or.inr hp))
    have sane := Matching.keeps [] rest
    change one a w = true at atHead
    simp [path,hv,now,sane,hw,atHead,later,named,guard,Bind.bind,Option.bind]

end Joint.CastStage
