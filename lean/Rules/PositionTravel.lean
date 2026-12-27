import Rules.PositionEnter
import Rules.EventStockLookup

namespace Rule.Position
open Casting Deal Deal.Evidence Progress Machine Space.Cost Space.Safety Ledger Invariant
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

def validArea (v : V) := ∃ z ∈ "远方" :: "移除" :: boardNames, v = V.key "区域" z
def validLoc (x : V) := ∃ a z, x = .pair a z ∧ validArea z
def good (xs : List V) := ∀ x ∈ xs, validLoc x

theorem to_rows {xs} (h : good xs) :
    ∃ ps : List (V × V), xs = ps.map (fun p => V.pair p.1 p.2) ∧
    ∀ p ∈ ps, validArea p.2 := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,z,rfl,valid⟩ := h _ (List.mem_cons_self ..)
    obtain ⟨ps,rfl,tail⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨(a,z)::ps,rfl,by simpa using And.intro valid tail⟩

theorem valid_read {a : V} (ps : List (V × V)) (v : V)
    (legal : ∀ p ∈ ps, validArea p.2) (hit : validArea v ∨ a ∈ ps.map Prod.fst) :
    validArea (ps.foldl (fun r p => if p.1 = a then p.2 else r) v) := by
  induction ps generalizing v with
  | nil => simpa using hit
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih _ (fun q m => legal q (List.mem_cons_of_mem _ m))
    split
    · exact .inl (legal _ (List.mem_cons_self ..))
    · rename_i ne
      simpa [Ne.symm ne] using hit

theorem read_area {lib snap env a e xs z}
    (old : snap.now.lookup "loc" = some (.many .seq locT xs))
    (valid : good xs) (mem : a ∈ xs.map key)
    (free : independent "实区" e)
    (name : eval lib snap env e = .ok a)
    (run : eval lib snap env (atArea e) = .ok z) : validArea z := by
  obtain ⟨ps,rfl,all⟩ := to_rows valid
  rw [atArea,lookup,eval.eq_8,field_now old,area,E.key,eval.eq_1] at run
  obtain ⟨_,eq1,run⟩ := ok_bind run
  cases eq1
  simp only [Pure.pure,Except.pure,Bind.bind,Except.bind] at run
  have seen := lookup_fold free name (by decide) ps (.key "区域" "候场")
  change _ = Except.ok z at run
  have eq := Except.ok.inj (seen.symm.trans run)
  rw [← eq]
  apply valid_read ps _ all
  right
  simpa only [List.map_map,Function.comp_def,key] using mem

theorem allowed_target {lib snap env u} {a : E}
    (flag : eval lib snap (("目的",u)::env)
      (either (Deal.boards.has (v "目的")) (every [a.eq (card "仙人"),f "hermit",
        (v "目的").eq (area "远方")])) = .ok (.b true)) : validArea u := by
  rcases or_cond flag with ⟨yes,_⟩|⟨_,hermit⟩
  · simp [Deal.boards,Constants.boards,E.has,v,eval.eq_5,eval.eq_1,eval.eq_2,List.lookup_cons,
      need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,List.contains_iff_mem] at yes
    rcases yes with rfl|rfl|rfl|rfl <;> simp [validArea,boardNames]
  · have seen := checked_each hermit _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
    simp [v,E.eq,area,E.key,eval.eq_5,eval.eq_1,eval.eq_2,List.lookup_cons,need,Bind.bind,
      Except.bind,Pure.pure,Except.pure,Binary.apply] at seen
    exact ⟨"远方",by simp,seen⟩

theorem permitted_area {lib snap env a e xs z dest}
    (old : snap.now.lookup "loc" = some (.many .seq locT xs))
    (valid : good xs) (mem : a ∈ xs.map key) (free : independent "实区" e)
    (name : ∀ u, eval lib snap (("目的",u)::env) e = .ok a)
    (run : eval lib snap env (permitted e dest) = .ok z) : validArea z := by
  rw [permitted,eval.eq_7] at run
  obtain ⟨u,_,run⟩ := ok_bind run
  rcases or_cond run with ⟨g,ok⟩|⟨_,bad⟩
  · have flag := checked_each g _ (List.mem_cons_self ..)
    simp [v,eval.eq_2,List.lookup_cons,need] at ok
    subst z
    exact allowed_target flag
  · exact read_area old valid mem free (name _) bad


theorem good_map {lib snap env name src body t xs ys}
    (input : eval lib snap env src = .ok (.many .seq t xs))
    (run : eval lib snap env (collect name src locT body) = .ok (.many .seq locT ys))
    (one : ∀ x ∈ xs, ∀ tail y, eval lib snap ((name,x)::tail) body = .ok y → validLoc y) :
    good ys := by
  have h := collected (R := fun _ y => validLoc y) run input (fun x m _ y r => one x m _ y r)
  intro y m
  obtain ⟨_,_,ok⟩ := h.backward _ m
  exact ok

theorem direct_good {snap env input xs ys}
    (old : snap.now.lookup "loc" = some (.many .seq locT xs))
    (valid : good xs)
    (run : eval directLib snap env (directMove input) = .ok (.many .seq locT ys)) :
    good ys := by
  apply good_map (field_now old) run
  intro x m tail y hit
  obtain ⟨a,z,read,e,rfl⟩ := Agree.pair_run hit
  have eq := first_key read
  refine ⟨a,z,rfl,permitted_area old valid (a:=a) ?_ (by decide) ?_ e⟩
  · rw [eq]; exact List.mem_map.mpr ⟨_,m,rfl⟩
  · intro u
    exact unaffected_dest read u
where
  unaffected_dest {lib s tail a x}
      (h : eval lib s (("位置项",x)::tail) (v "位置项").first = .ok a) (u : V) :
      eval lib s (("目的",u)::("位置项",x)::tail) (v "位置项").first = .ok a := by
    rw [E.first,eval.eq_4,v,eval.eq_2] at h ⊢
    exact h

theorem moved_good {snap env input xs ys}
    (old : snap.now.lookup "loc" = some (.many .seq locT xs))
    (valid : good xs)
    (run : eval Round.program.library snap env (.call "G2.移位" input) =
      .ok (.many .seq locT ys)) : good ys := by
  obtain ⟨_,_,body⟩ := Friendly.Evidence.extracted move_site run
  change eval movesLib _ _ (relocate _ _) = _ at body
  rw [relocate,eval.eq_7] at body
  obtain ⟨_,first,next⟩ := ok_bind body
  obtain ⟨_,_,dir⟩ := Friendly.Evidence.extracted direct_site first
  change eval directLib _ _ (directMove _) = _ at dir
  obtain ⟨mid,rfl,same⟩ := map_keys (field_now old) dir (by
    intro x _ tail y row
    obtain ⟨_,_,h,_,rfl⟩ := Agree.pair_run row
    exact first_key h)
  have ok := direct_good old valid dir
  have read : ∀ env, eval movesLib snap (("直接移位",.many .seq locT mid)::env)
      (v "直接移位") = .ok (.many .seq locT mid) := by
    intro env; rw [v,eval.eq_2]; rfl
  apply good_map (read _) next
  intro x m tail y hit
  rcases or_cond hit with ⟨g,main⟩|⟨_,r⟩
  · obtain ⟨a,head,seen⟩ := equal_values (checked_both g).1
    rw [card,E.key,eval.eq_1] at seen
    cases seen
    have eq := first_key head
    obtain ⟨b,z,_,e,rfl⟩ := Agree.pair_run main
    refine ⟨b,z,rfl,permitted_area old valid (a:=.key "卡" "从者") ?_ (by decide) ?_ e⟩
    · rw [← same,eq]
      exact List.mem_map.mpr ⟨_,m,rfl⟩
    · intro u
      rw [card,E.key,eval.eq_1]; rfl
  · simp [v,eval.eq_2,List.lookup_cons,need] at r
    rw [← r]
    exact ok _ m

theorem travel_good {snap env e xs out}
    (old : snap.now.lookup "loc" = some (.many .seq locT xs))
    (valid : good xs) (tag : preserved e = true)
    (run : eval Round.program.library snap env e = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧ good ys := by
  obtain ⟨ys,rfl,_⟩ := same_keys old tag run
  refine ⟨_,rfl,?_⟩
  unfold preserved at tag
  split at tag <;> try contradiction
  · rw [beq_iff_eq.mp tag] at run
    exact moved_good old valid run
  · rw [sameE_eq tag] at run
    rcases or_cond run with ⟨_,effect⟩|⟨_,effect⟩
    · obtain ⟨_,_,_,read,_,_⟩ := flat_trace effect
      obtain ⟨mid,eq,_⟩ := moved old read
      cases eq
      have ok := moved_good old valid read
      apply good_map read effect
      intro x m tail y hit
      rcases or_cond hit with ⟨_,drop⟩|⟨_,keep⟩
      · obtain ⟨a,z,_,r,rfl⟩ := Agree.pair_run drop
        rw [area,E.key,eval.eq_1] at r
        cases r
        exact ⟨a,_,rfl,"移除",by simp,rfl⟩
      · simp [v,eval.eq_2,List.lookup_cons,need] at keep
        rw [← keep]
        exact ok _ m
    · exact moved_good old valid effect
end Rule.Position
