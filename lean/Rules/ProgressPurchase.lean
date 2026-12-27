import Rules.ProgressPrice
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def pricedRoots := ["G12.声明","G12.J任意","G7.无视","G5.生者","F1.身份","G2.版图密谋","G10.实参"]
def pricedFields := ["phase","m","actDone","day","dead","loc","roleMap","y","attached","meter",
  "x","tokens","noHost","days","used","loop","territory","henchman","roster","calendar","inLoop",
  "serial","virtual"]

def pricedReads := (View.past,"loop") :: pricedFields.map (View.now, ·)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 4600000 in
theorem priced_closed : sealedViews Round.program.library pricedReads pricedRoots = true :=
  by decide +kernel

theorem price_frame {s t : Snapshot} (env : Row)
    (fixed : ∀ k, k ≠ "finaleRecords" → s.now.lookup k = t.now.lookup k)
    (past : s.past = t.past) (ty : s.pastTy = t.pastTy) :
    eval Round.program.library s env (E.call "G12.声明" Flow.x) =
    eval Round.program.library t env (E.call "G12.声明" Flow.x) := by
  have keep : "finaleRecords" ∉ pricedFields := by decide
  apply views_equal _ _ priced_closed _ _ (by decide +kernel)
  intro w k m
  rcases List.mem_cons.mp m with equal|present
  · cases equal; simp only [readAt,past,ty]
  · obtain ⟨_,member,eq⟩ := List.mem_map.mp present
    cases eq
    simp only [readAt,fixed _ (fun eq => keep (eq ▸ member))]

theorem menu_witness {s env x u}
    (run : eval Round.program.library s env Round.actMenu = .ok u) (seen : Has x u) :
    ∃ rows payload, eval actLib s [("_单位",.b true)] Round.powersTable = .ok rows ∧
      Has (.pair x payload) rows := by
  obtain ⟨_,_,_,src,r,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,m⟩ := seen
  rw [r] at eq
  cases eq
  obtain ⟨key,member,_,⟨_,_,_,single⟩,h⟩ := back _ m
  have got := Agree.one_run single (show Has x _ from ⟨_,_,_,rfl,h⟩)
  rw [E.first,eval.eq_4] at got
  obtain ⟨_,a,b⟩ := ok_bind got
  simp [v,eval.eq_2,List.lookup_cons,need] at a
  cases a
  cases key <;> try contradiction
  cases b
  have located : locate "G12.J任意" Round.program.library =
      some (pureDef "G12.J任意" (seqT Round.powerT) Round.powersTable,actLib) := rfl
  rw [Round.actTable,expr,eval.eq_9,located,E.b,eval.eq_1] at src
  exact ⟨_,_,src,_,_,_,rfl,member⟩

def takeAct (lib : Library) (s : Snapshot) (x prev entry : V) :=
  eval lib s [("能力行",entry),("命中.能力行",prev),("输入",x)]
    (.cond ((v "能力行").first.eq Flow.x) (v "能力行").second (v "命中.能力行"))

theorem lookup_complete {lib s x initial result all} {xs : List V}
    (contained : xs ⊆ all)
    (present : V.pair x initial ∈ all ∨ ∃ v, V.pair x v ∈ xs)
    (run : xs.foldlM (takeAct lib s x) initial = .ok result) :
    V.pair x result ∈ all := by
  induction xs generalizing initial with
  | nil =>
    cases run
    exact present.resolve_right (by simp)
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,step,tail⟩ := ok_bind run
    apply ih (fun _ q => contained (List.mem_cons_of_mem _ q)) _ tail
    rcases or_cond step with ⟨yes,hit⟩|⟨no,keep⟩
    · obtain ⟨_,selected,same⟩ := equal_values yes
      simp [Flow.x,v,eval.eq_2,List.lookup_cons,need] at same
      cases same
      simp [E.first,E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind]
        at selected hit
      cases a <;> try contradiction
      cases selected
      cases hit
      exact .inl (contained (List.mem_cons_self ..))
    · simp [v,eval.eq_2,List.lookup_cons,need] at keep
      cases keep
      rcases present with seen|⟨v,mem⟩
      · exact .inl seen
      rcases List.mem_cons.mp mem with rfl|rest
      · simp [Flow.x,E.eq,E.first,Casting.v,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,
          need,Bind.bind,Except.bind,Binary.apply,Unary.apply] at no
      · exact .inr ⟨v,rest⟩

theorem acted_entry {s x input payload rows}
    (available : eval actLib s [("_单位",.b true)] Round.powersTable = .ok rows)
    (offered : Has (.pair x input) rows)
    (call : eval Round.program.library s [("输入",x)] (E.call "G12.声明" Flow.x) = .ok payload) :
    Has (.pair x payload) rows := by
  have located : locate "G12.声明" Round.program.library = some
    (⟨"G12.声明","输入",Round.optionT,.pair Round.stampT Round.payloadT,Round.actTaken⟩,
      Round.program.library.drop 2) := rfl
  have table : locate "G12.J任意" (Round.program.library.drop 2) =
    some (pureDef "G12.J任意" (seqT Round.powerT) Round.powersTable,actLib) := rfl
  have arg : eval Round.program.library s [("输入",x)] Flow.x = .ok x := by
    rw [Flow.x,v,eval.eq_2]; rfl
  rw [eval.eq_9,located,arg] at call
  change eval (Round.program.library.drop 2) s [("输入",x)] Round.actTaken = _ at call
  rw [Round.actTaken,lookup,eval.eq_8] at call
  obtain ⟨_,src,h⟩ := ok_bind call
  rw [Round.actTable,expr,eval.eq_9,table,E.b,eval.eq_1] at src
  change eval actLib s [("_单位",.b true)] Round.powersTable = _ at src
  rw [available] at src
  cases src
  obtain ⟨kind,ty,xs,rfl,mem⟩ := offered
  cases kind <;> try contradiction
  obtain ⟨_,_,fold⟩ := ok_bind h
  exact ⟨_,_,_,rfl,lookup_complete (lib := Round.program.library.drop 2) (s := s)
    (fun _ p => p) (.inr ⟨input,mem⟩) fold⟩

end Rule.Progress
