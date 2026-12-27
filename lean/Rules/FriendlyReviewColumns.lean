import Rules.FriendlyReviewBudget

namespace Rule.Friendly.Evidence.Log
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def usedVars := ["涉及","候选项","来源地","累计.来源地","范围卡","累计.范围卡",
    "相关筹","累计.相关筹","相关附着","累计.相关附着"]

def dateGuard := every [(rowField true "loop").eq (f "loop"),
    (rowField true "day").eq (f "day"),(rowField true "phase").eq (f "phase")]
def segment := E.cond dateGuard (Flow.grantOne (priorRow item)) (.empty .seq retryTableT)
def indices := E.un .range (v "历史.loop").size
def body := flat "前缀号" indices retryTableT segment
def withCols (ks : List String) := ks.foldr (fun k xs => E.bind ("历史." ++ k) (.field .past k) xs) body

def Column (s : Snapshot) (env : Row) (k : String) :=
  ∃ t xs, env.lookup ("历史." ++ k) = some (.many .seq t xs) ∧ xs.length = s.past.length ∧
    ∀ (i : Nat) (row : Row), s.past[i]? = some row → ∃ value, row.lookup k = some value ∧ xs[i]? = some value

theorem values {s k xs} (ok : readAt s .past k = .ok xs) :
    ∃ t ys, xs = .many .seq t ys ∧ ys.length = s.past.length ∧
      ∀ (i : Nat) (row : Row), s.past[i]? = some row → ∃ value, row.lookup k = some value ∧ ys[i]? = some value := by
  rw [readAt] at ok
  obtain ⟨t,_,rest⟩ := ok_bind ok
  obtain ⟨ys,input,valid⟩ := ok_bind rest
  clear ok rest
  cases valid
  refine ⟨t,ys,rfl,?_⟩
  generalize s.past = rows at input ⊢
  induction rows generalizing ys with
  | nil =>
    cases input
    simp
  | cons r rows ih =>
    rw [List.mapM_cons] at input
    obtain ⟨v,found,input⟩ := ok_bind input
    obtain ⟨vs,tail,input⟩ := ok_bind input
    cases input
    obtain ⟨len,atRow⟩ := ih vs tail
    refine ⟨by simp [len],?_⟩
    intro i row hit
    cases i with
    | zero =>
      change some r = some row at hit
      cases hit
      exact ⟨v,need_hit found,rfl⟩
    | succ i => exact atRow i row hit

theorem column_set {s lib env ks z}
    (ran : eval lib s env (withCols ks) = .ok z) :
    ∃ env', eval lib s env' body = .ok z ∧
      (∀ k ∈ ks, Column s env' k) ∧
      ∀ k, k ∉ ks.map ("历史." ++ ·) → env'.lookup k = env.lookup k := by
  induction ks generalizing env with
  | nil => exact ⟨env,ran,by simp,by simp⟩
  | cons k ks ih =>
    change eval lib s env (.bind ("历史." ++ k) (.field .past k) (withCols ks)) = _ at ran
    rw [eval.eq_7,eval.eq_3] at ran
    obtain ⟨val,old,ran⟩ := ok_bind ran
    obtain ⟨next,go,cols,same⟩ := ih ran
    refine ⟨next,go,?_,?_⟩
    · intro name here
      rcases List.mem_cons.mp here with eq|m
      · subst name
        by_cases m : k ∈ ks
        · exact cols _ m
        · obtain ⟨t,ys,eq,len,elems⟩ := values old
          refine ⟨t,ys,?_,len,elems⟩
          rw [same ("历史." ++ k) (by
            intro hit
            obtain ⟨j,seen,e⟩ := List.mem_map.mp hit
            have z : j.toList = k.toList :=
              List.append_cancel_left (as := "历史.".toList) (congrArg String.toList e)
            have eqKey : j = k := by cases j; cases k; cases z; rfl
            exact m (eqKey ▸ seen))]
          simp [List.lookup_cons,eq]
      · exact cols _ m
    · intro name fresh
      rw [List.map_cons,List.mem_cons,not_or] at fresh
      rw [same name fresh.2,List.lookup_cons]
      rw [show (name == "历史." ++ k) = false from by simp [fresh.1]]

theorem all_read :
    sections.all (fun k => (grant program.schema 200 .now k).isSome) := by decide +kernel

theorem current {s} (reads : Readable program.schema 200 s) {k} (m : k ∈ sections) :
    ∃ value, s.now.lookup k = some value := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all_read k m)
  obtain ⟨v,e,_⟩ := reads _ _ _ h
  exact ⟨v,need_hit (by rw [readAt] at e; exact e)⟩

theorem atIndex {s env k i} {r : Row} (col : Column s env k)
    (reads : Readable program.schema 200 s) (m : k ∈ sections)
    (id : env.lookup "前缀号" = some (.n i)) (hit : s.past[i]? = some r) (lib : Library) :
    ∃ value, r.lookup k = some value ∧ eval lib s env (rowField true k) = .ok value := by
  obtain ⟨t,xs,field,_,given⟩ := col
  obtain ⟨v,haveV,getV⟩ := given _ _ hit
  obtain ⟨now,got⟩ := current reads m
  refine ⟨v,haveV,?_⟩
  simp [rowField,Casting.get,Casting.v,f,eval.eq_2,eval.eq_3,eval.eq_5,readAt,got,id,field,getV,
    need,Bind.bind,Except.bind,Binary.apply]

end Rule.Friendly.Evidence.Log
