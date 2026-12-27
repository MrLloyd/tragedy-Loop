import Rules.ProgressPermit
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def fixesStamp (owner : E) (facts : Signs) (term : E) :=
  powerKeys.any (fun k => sameE term (Round.stamp owner (txt k)) &&
    facts.any (confirms owner k))

def inspectRows (owner : E) : E → Signs → Bool
  | .lit (.many .seq _ []), _ => true
  | .cond g a b,seen => inspectRows owner a ((true,g)::seen) && inspectRows owner b seen
  | .bin .append a b,seen => inspectRows owner a seen && inspectRows owner b seen
  | .fold i a input (.lit (.many .seq _ [])) (.bin .append (.var accName) body),seen =>
      a == "累计." ++ i && accName == a && Away owner i && Away owner a &&
        inspectRows owner body ((false,input)::seen)
  | .un (.one .seq) (.bin .pair _ (.bin .pair tag _)),seen => fixesStamp owner seen tag
  | _,_ => false

def stampList (persons : List V) (day phase : V) :=
  persons.flatMap fun who => powerKeys.map (receipt day phase who)

def NewAct (s : Snapshot) (persons : List V) (stamp : V) :=
  ∃ day phase, s.now.lookup "day" = some day ∧ s.now.lookup "phase" = some phase ∧
    stamp ∈ stampList persons day phase ∧ stamp ∉ Invariant.items s.now "actDone"

def Recognized (lib : Library) (s : Snapshot) (persons : List V) (env : Row) (owner : E) :=
  ∀ val, eval lib s env owner = .ok val → val ∈ persons

def NewRow (s : Snapshot) (persons : List V) (x : V) :=
  ∃ label stamp rest, x = .pair label (.pair stamp rest) ∧ NewAct s persons stamp

theorem emitted_receipt {s env lib owner facts people term val}
    (bound : Recognized lib s people env owner) (ok : Justified lib s env owner facts)
    (code : fixesStamp owner facts term = true) (run : eval lib s env term = .ok val) :
    NewAct s people val := by
  obtain ⟨k,key,h⟩ := List.any_eq_true.mp code
  obtain ⟨eq,fresh⟩ := Bool.and_eq_true_iff.mp h
  rw [sameE_eq eq] at run
  obtain ⟨date,_,d,a,rfl⟩ := unpair_eval run
  obtain ⟨phase,_,p,b,rfl⟩ := unpair_eval a
  obtain ⟨who,_,w,c,rfl⟩ := unpair_eval b
  rw [txt,E.key,eval.eq_1] at c
  cases c
  rw [f,eval.eq_3,readAt] at d p
  have day := need_hit d
  have stage := need_hit p
  exact ⟨date,phase,day,stage,List.mem_flatMap.mpr
    ⟨who,bound _ w,List.mem_map.mpr ⟨k,key,rfl⟩⟩,ok k fresh _ _ _ day stage w⟩

theorem inspect_rows {s env lib owner facts people term val x}
    (clean : CleanScope owner = true)
    (bound : Recognized lib s people env owner) (ok : Justified lib s env owner facts)
    (code : inspectRows owner term facts = true)
    (run : eval lib s env term = .ok val) (seen : Has x val) : NewRow s people x := by
  induction term,facts using inspectRows.induct generalizing env val with
  | case1 t =>
    rw [eval.eq_1] at run
    cases run
    obtain ⟨_,_,_,e,m⟩ := seen
    cases e
    contradiction
  | case2 g a b facts ia ib =>
    rw [inspectRows,Bool.and_eq_true] at code
    rcases or_cond run with ⟨hit,left⟩|⟨_,right⟩
    · exact ia bound (add_choice clean ok hit) code.1 left seen
    · exact ib bound ok code.2 right seen
  | case3 a b facts ia ib =>
    rw [inspectRows,Bool.and_eq_true] at code
    rcases Agree.from_cat run seen with ⟨_,h,m⟩|⟨_,h,m⟩
    · exact ia bound ok code.1 h m
    · exact ib bound ok code.2 h m
  | case4 i a input t name body facts ih =>
    rw [inspectRows] at code
    simp only [Bool.and_eq_true,beq_iff_eq] at code
    obtain ⟨⟨⟨⟨rfl,rfl⟩,one⟩,two⟩,valid⟩ := code
    change eval lib s env (flat i input t body) = .ok val at run
    obtain ⟨_,_,_,src,e,_,back⟩ := flat_trace run
    obtain ⟨_,_,_,eq,m⟩ := seen
    rw [e] at eq
    cases eq
    obtain ⟨u,mem,_,⟨prev,_,_,step⟩,has⟩ := back _ m
    have good := add_source (prev := prev) clean ok one two src (x := u) ⟨_,_,_,rfl,mem⟩
    apply ih _ good valid step ⟨_,_,_,rfl,has⟩
    intro a id
    rw [away_eval one,away_eval two] at id
    exact bound _ id
  | case5 a b c facts =>
    rw [inspectRows] at code
    obtain ⟨_,_,_,pair,rfl⟩ := unpair_eval (Agree.one_run run seen)
    obtain ⟨_,_,stamp,_,rfl⟩ := unpair_eval pair
    exact ⟨_,_,_,rfl,emitted_receipt bound ok code stamp⟩
  | case6 => rw [inspectRows] at code <;> first | assumption | contradiction

end Rule.Progress
