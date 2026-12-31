import Protagonist.ModuleEventRevealed

/-! 有自白时，所有普通分量在移动、死亡、附着、槽值列都为空。
    隔离路径整体没有任何揭示，不能与自白的普通分量混作同一选择。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

open Delta.KeyImpact

variable {p : Actor} {part : V}

variable {gate : E} {dest : Exit} {j : Nat} {a seat : String} {result meta x : V}
  {board : Panel} {vs : List V} {tpe : Ty}

def Column (x : V) (j : Nat) (value : V) :=
  ∀ ⦃lib snap env e⦄, eval lib snap env e = .ok x → eval lib snap env (Event.col j e) = .ok value

theorem column_of {es : List E} {last e : E} {v : V}
    (ran : eval lib snap env (es.foldr E.pair last) = .ok x)
    (index : es[j]? = some e) (value : eval lib snap env e = .ok v) :
    Column x j v := by
  induction es generalizing j x with
  | nil => simp at index
  | cons a es ih =>
    obtain ⟨u,w,r,s,rfl⟩ := Event.Routes.pair_run ran
    intro lib snap env term read
    cases j with
    | zero =>
      simp at index; subst a
      cases Except.ok.inj (r.symm.trans value)
      change eval lib snap env term.first = _
      rw [E.first,eval.eq_4,read];rfl
    | succ j =>
      have next : eval lib snap env term.second = .ok w := by rw [E.second,eval.eq_4,read];rfl
      rw [Event.col,Event.afterCols,List.range_succ_eq_map,List.foldl_cons,List.foldl_map]
      exact ih s index next

structure Steady (x : V) : Prop where
  moves : Column x 2 (.many .seq locT [])
  deaths : Column x 3 (.many .bag Death.requestTy [])
  attached : Column x 5 (.many .seq placeT [])
  meter : Column x 8 (.n 0)

theorem unaffected {ex messages : E}
    (run : eval lib snap env (Event.Impact.data {exposures := ex,messages := messages}) = .ok x) :
    Steady x := by
  unfold Event.Impact.data at run
  exact ⟨column_of (e:=Event.noLoc) run rfl (by rw [Event.noLoc,E.empty,eval.eq_1];rfl),
    column_of (e:=Death.empty) run rfl (by rw [Death.empty,E.empty,eval.eq_1];rfl),
    column_of (e:=.empty .seq placeT) run rfl (by rw [E.empty,eval.eq_1];rfl),
    column_of (e:=.n 0) run rfl (by rw [E.n,eval.eq_1];rfl)⟩

def neutral (e : E) (ds : List Way) :=
  ds.isEmpty && (sameE e (Event.Impact.data {}) ||
    sameE e (Event.reveal Event.t).data || sameE e (Event.reveal (Deal.current Event.actor)).data)

theorem plain {ds : List Way} (tag : Rule.Source.inspect neutral expr ds = true)
    (read : eval lib snap env expr = .ok out) : InPath Steady ds out := by
  apply inspect_ok (valid := fun _ => True) _ _ tag trivial read
  · intros;trivial
  · intro env _ e path good val run
    simp only [neutral,Bool.and_eq_true,List.isEmpty_iff,Bool.or_eq_true] at good
    rw [good.1]
    rcases good.2 with (h|h)|h <;> rw [sameE_eq h] at run <;> exact unaffected run

theorem still_empty : EmptyOK Steady := by
  intro lib s env value read
  exact plain (by decide +kernel) read

theorem still_accept (snap : Snapshot) : Accepted Words snap Steady := by
  have checked : recipes.all (fun b => b.keys.all (fun k =>
      !["","MZ.E9","LL.E8"].contains k ||
      (b.formulae.all (fun f => match f.body with
        | .bind _ e _ => Rule.Source.inspect neutral e rowPath
        | _ => false)))) := by decide +kernel
  intro b inside k mem allowed f part tail body i _ _ eq result run
  have cert := List.all_eq_true.mp (List.all_eq_true.mp checked _ inside) _ mem
  have present : ["","MZ.E9","LL.E8"].contains k = true := by
    simp [Words,Confessor] at allowed
    simpa using allowed
  rw [present,Bool.not_true,Bool.false_or] at cert
  have ok := List.all_eq_true.mp cert _ part
  rw [eq] at ok
  exact plain ok run

end Joint.ModuleSupport.Origin.Track
