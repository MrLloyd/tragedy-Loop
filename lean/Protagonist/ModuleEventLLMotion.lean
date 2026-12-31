import Protagonist.ModuleEventOriginTable
import Protagonist.ModuleIncidentBatch

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}


/-! LL.R2 要读都市修正值。先从正式 301 的键域和选参证明
    发生移动的失踪段不能有死亡请求，其余 LL 段没有移动。 -/
open Rule.Space Rule.Death Delta Rule.Event.Evidence
variable {w : List Way} {e : Section} {key actor note : String} {vs : List V}
  {term : E} {P : String → Prop}

def BlankPath (ds : List Way) := InPath (fun _ => False) ds
def clearPath (ds : List Way) (e : E) := Rule.Source.inspect (fun _ _ => false) e ds

theorem path_false (ok : clearPath w term = true) (test : eval lib snap env term = .ok out) :
    BlankPath w out := by
  exact inspect_ok (valid:=fun _ => True) (by intros;trivial)
    (by intro _ _ _ _ bad;contradiction) ok trivial test

def all_clear (path : List Way) (keys : List String) (b : Event.Recipe) :=
  b.keys.all fun k => !keys.contains k || b.formulae.all fun f =>
    match f.body with
    | .bind _ raw _ => clearPath (.each::.right::path) raw
    | _ => false

theorem path_accept {keys : List String}
    (check : Event.recipes.all (all_clear w keys) = true) (snap : Snapshot) :
    Accepted (fun k => k ∈ keys) snap (BlankPath w) := by
  intro b m k inside ok f idx tail body i _ _ defn result run
  have cert := List.all_eq_true.mp (List.all_eq_true.mp check _ m) _ inside
  rw [List.contains_iff_mem.mpr ok,Bool.not_true,Bool.false_or] at cert
  have empty := List.all_eq_true.mp cert _ idx
  rw [defn] at empty
  exact path_false (w:=.each::.right::w) empty run

def walkPath : List Way := [.right,.right,.left,.each]
def diePath : List Way := [.right,.right,.right,.left,.each]
def stillLL := "" :: (((directory "LL").map (·.2.1)).erase "LL.E4")
def moveLL := ["","LL.E4"]

theorem motion_checks :
    Event.recipes.all (all_clear walkPath stillLL) = true ∧
    Event.recipes.all (all_clear diePath moveLL) = true := by decide +kernel

theorem ll_closed {keys : List String} (isLL : keys = stillLL ∨ keys = moveLL) :
    Closed (fun k => k ∈ keys) := by
  have disjoint : ∀ x ∈ Event.calls, x.1 ∉ stillLL ∧ x.1 ∉ moveLL := by decide +kernel
  intro x y m h
  rcases isLL with rfl|rfl
  · exact False.elim ((disjoint _ m).1 h)
  · exact False.elim ((disjoint _ m).2 h)

theorem batch_elements (init : Start q (d.json r g) root)
    (before : Before root s t n l env gate dest)
    (saved : t.now.lookup "eventBatch" = some (.many .seq Event.impactT vs)) :
    Elements vs Event.impactT := by
  obtain ⟨_,read,typed⟩ :=
    (Invariant.reachable_layout init.1 (.extend before.prev before.actual.raw)).1.1 "eventBatch" _ rfl
  change t.now.lookup "eventBatch" = _ at read
  rw [saved] at read;cases read
  obtain ⟨_,eq,each⟩ := typed_many typed
  cases eq;exact each

theorem empty_moves (typed : Typed out Event.impactT) (blank : BlankPath walkPath out) :
    Column out 2 (.many .seq locT []) := by
  obtain ⟨_,_,rfl,_,h⟩ := typed_pair typed
  obtain ⟨_,_,rfl,_,h⟩ := typed_pair h
  obtain ⟨_,_,rfl,h,_⟩ := typed_pair h
  obtain ⟨ys,rfl,_⟩ := typed_many h
  cases ys with
  | nil =>
    intro lib snap env term read
    change eval _ _ _ term.second.second.first = _
    rw [E.first,E.second,E.second,eval.eq_4,eval.eq_4,eval.eq_4,read];rfl
  | cons x xs =>
    exact False.elim (blank _ _ rfl _ _ rfl _ _ rfl x ⟨_,_,_,rfl,List.mem_cons_self⟩)

theorem empty_deaths (typed : Typed out Event.impactT) (blank : BlankPath diePath out) :
    Column out 3 (.many .bag requestTy []) := by
  obtain ⟨_,_,rfl,_,h⟩ := typed_pair typed
  obtain ⟨_,_,rfl,_,h⟩ := typed_pair h
  obtain ⟨_,_,rfl,_,h⟩ := typed_pair h
  obtain ⟨_,_,rfl,h,_⟩ := typed_pair h
  obtain ⟨ys,rfl,_⟩ := typed_many h
  cases ys with
  | nil =>
    intro lib snap env term read
    change eval _ _ _ term.second.second.second.first = _
    rw [E.first,E.second,E.second,E.second,eval.eq_4,eval.eq_4,eval.eq_4,eval.eq_4,read];rfl
  | cons x xs =>
    exact False.elim (blank _ _ rfl _ _ rfl _ _ rfl _ _ rfl x ⟨_,_,_,rfl,List.mem_cons_self⟩)

theorem empty_requests {expr : E}
    (rows : eval lib snap env expr = .ok (.many .seq Event.impactT vs))
    (zero : ∀ x ∈ vs, Column x 3 noRequests) :
    eval lib snap env (Event.allDeaths expr) = .ok noRequests := by
  unfold Event.allDeaths
  apply constant_fold rows (by rw [Death.empty,E.empty,eval.eq_1];rfl)
  intro x m
  let args := ("并死",x)::("死袋",noRequests)::env
  have read : eval lib snap args (v "并死") = .ok x := by rw [v,eval.eq_2];rfl
  have prior : eval lib snap args (v "死袋") = .ok noRequests := by rw [v,eval.eq_2];rfl
  rw [E.cat,eval_at_bin _ prior (zero x m read)];simp [noRequests,Binary.apply,V.pack,arrange]

theorem ll_motion (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (before : Before root s t n l env gate dest) (frame : Incident.From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) (mode : g.p.y = "LL.R2") :
    t.now.lookup "moves" = some (.many .seq locT []) ∨ t.now.lookup "deathRequests" = some noRequests := by
  have ll : r.m = "LL" := by
    have check : (Rule.Progress.items Constants.rules).all fun
        | .pair (.key _ z) (.pair (.key _ ruleName) _) => ruleName != "LL.R2" || z == "LL"
        | _ => true := by decide +kernel
    obtain ⟨_,hit⟩ := (sides_actual dec init).main
    simpa [mode] using List.all_eq_true.mp check _ hit
  have allowed := scheduled dec line
  rw [ll] at allowed
  have cases : key ∈ stillLL ∨ key ∈ moveLL := by
    rcases allowed with rfl|m
    · exact .inl List.mem_cons_self
    exact (by decide +kernel : ∀ k ∈ (directory "LL").map (·.2.1), k ∈ stillLL ∨ k ∈ moveLL) _ m
  obtain ⟨j,hi,id⟩ := before.key
  have patch := (choice_data before.actual.mem id hi).2.1
  rcases cases with m|m
  · have tracks := frame.stored init dec line (ll_closed (.inl rfl)) List.mem_cons_self m
    obtain ⟨mid,vs,batch,each⟩ := Incident.batch before init tracks List.mem_cons_self
      (by decide +kernel) (φ:=BlankPath walkPath)
      (by intro _ _ _ _ read;exact path_false (w:=.each::.right::walkPath) (by decide +kernel) read)
      (path_accept motion_checks.1 _)
    have typed := batch_elements init before batch.saved
    have none := empty_column batch.selected (fun x h => empty_moves (typed _ h) (each x h))
    exact .inl (batch.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨8,rfl⟩) none)
  · have tracks := frame.stored init dec line (ll_closed (.inr rfl)) List.mem_cons_self m
    obtain ⟨mid,vs,batch,each⟩ := Incident.batch before init tracks List.mem_cons_self
      (by decide +kernel) (φ:=BlankPath diePath)
      (by intro _ _ _ _ read;exact path_false (w:=.each::.right::diePath) (by decide +kernel) read)
      (path_accept motion_checks.2 _)
    have typed := batch_elements init before batch.saved
    have none := empty_requests batch.selected (fun x h => empty_deaths (typed _ h) (each x h))
    exact .inr (batch.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩) none)

end Joint.ModuleSupport.Origin.Track
