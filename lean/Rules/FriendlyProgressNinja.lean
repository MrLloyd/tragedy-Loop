import Rules.FriendlyProgress
import Rules.DealSafetyFold

namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
theorem queryValue {schema p lib s k arg val d ds}
    (site : locate k lib = some (d,ds))
    (run : query schema p lib s k arg = .ok val) :
    eval ds (restrict schema p s) [(d.arg,arg)] d.body = .ok val := by
  rw [query] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨q,t⟩,hit,run⟩ := ok_bind run
  rw [site] at hit
  cases hit
  dsimp only at run
  split at run
  · contradiction
  · simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at run
    split at run
    · cases run
    · rename_i x eq
      split at run <;> cases run
      exact eq

def permitted := (["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"].map (V.key "模组"))
def scope := E.cond scopeOK pass (problem (txt "范围外") (txt ""))

theorem scope_ok {s : Snapshot} {lib env m value} (lookup : s.now.lookup "m" = some m)
    (e : eval lib s env scope = .ok value) (bad : m ∉ permitted) :
    value = .just (.pair (.key "文本" "范围外") (.pair (.key "文本" "") (.null cardT))) := by
  have fOK := Deal.Evidence.field_now (lib := lib) (env := env) (s := s) lookup
  have h : eval lib s env (E.has (.lit Constants.modules) (f "m")) = .ok (.b false) := by
    rw [E.has,eval.eq_5,eval.eq_1,fOK]
    change Except.ok (V.b (permitted.contains m)) = _
    simp [bad]
  have no : eval lib s env scopeOK = .ok (.b false) := by
    change eval lib s env (.cond (E.has (.lit Constants.modules) (f "m")) _ (.b false)) = _
    simp only [eval.eq_6,h,E.b,eval.eq_1]; rfl
  rw [scope,eval.eq_6,no] at e
  simp only [problem,txt,E.key,E.pair,eval.eq_4,eval.eq_5,eval.eq_1] at e
  exact (Except.ok.inj e).symm

def checkScope (rest : E) :=
  E.bind "诊断" (expr "F2.范围") (.cond (present (v "诊断")) (v "诊断") rest)
theorem has_scope {s : Snapshot} {lib env m rest ds}
    (site : locate "F2.范围" lib = some (pureDef "F2.范围" verdictT scope,ds))
    (lookup : s.now.lookup "m" = some m)
    (e : eval lib s env (checkScope rest) = .ok (.null problemT)) : m ∈ permitted := by
  apply Classical.byContradiction
  intro bad
  rw [checkScope,eval.eq_7] at e
  obtain ⟨v,r,more⟩ := ok_bind e
  obtain ⟨_,_,evalVal⟩ := extracted site r
  rw [scope_ok lookup evalVal bad] at more
  simp [Casting.v,present,eval.eq_6,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,
    Bind.bind,Except.bind] at more

theorem valid_modules {r : Row} {m} (valid : Valid r) (lookup : r.lookup "m" = some m) :
    m ∈ permitted := by
  let d := Formula.mk "F2.Valid" "未定" (.opt Casting.textT) verdictT (firstProblem validators)
  let ds := Casting.library.tail
  have first : locate "F2.Valid" Casting.library = some (d,ds) := rfl
  have second : locate "F2.范围" ds = some (pureDef "F2.范围" verdictT scope, ds.tail) := rfl
  have e := queryValue first valid.2
  have hit : (restrict Casting.schema 0 ⟨r,[],[],[]⟩).now.lookup "m" = some m :=
    (visible_lookup (by decide : grant Casting.schema 0 .now "m" = some scopeT) r).trans lookup
  exact has_scope (rest := firstProblem validators.tail) second hit e

/-- MZ.I7 保留照实揭示，任意替名只能扩充这一个标签。 -/
theorem ninja_available {s : Snapshot} : Positive Round.program.library s ninjaMenu :=
  Deal.Evidence.positive_collect (positive_cat positive_one)

theorem ninja_progress {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt "忍者替换") :
    Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  apply pick_one (n := slot 11) verified full pc rfl rfl
  · exact fun _ => usable_select (who := History.author) (x := ninjaMenu) rfl
      (strong_usable rfl) ninja_available
  · exact fun a => direct_connections verified full a.1 rfl

end Rule.Friendly.Evidence
