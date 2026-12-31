import Protagonist.ModuleEventAreaEffect
import Protagonist.ModuleIncidentHero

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

/-! 对原始合袋折叠作归纳。每次追加均按正式表达排序，保留重复目标。 -/
open Rule.Space Rule.Death Delta
variable {p : Panel} {item : Item} {z : String} {vs ws : List V} {u₁ u₂ : Nat}
    {xs ov : List Death.Coord}

variable {e : Section} {key actor note : String} {j : Nat} {x : V}

open Rule.Event.Evidence
def AreaPart (r : Seed) (g : Input) (d : Digits) (p : Panel) (item : Item) (z : String) (x : V) :=
  ∃ m vs, m ≤ 1 ∧ Column x 3 (.many .bag requestTy vs) ∧ Quota r g d p item z m vs

def catPart (lib : Library) (snap : Snapshot) (env : Row) (acc x : V) :=
  eval lib snap (("并死",x)::("死袋",acc)::env) ((v "死袋").cat (Event.col 3 (v "并死")))

theorem fold_area (lib : Library) (snap : Snapshot) (env : Row)
    (each : ∀ x ∈ vs, AreaPart r g d p item z x)
    (h : Quota r g d p item z u₁ ws) :
    ∃ m ys, m ≤ u₁ + vs.length ∧
      vs.foldlM (catPart lib snap env) (.many .bag requestTy ws) = .ok (.many .bag requestTy ys) ∧
      Quota r g d p item z m ys := by
  induction vs generalizing u₁ ws with
  | nil => exact ⟨_,_,Nat.le_refl _,rfl,h⟩
  | cons x xs ih =>
    obtain ⟨j,ys,bound,column,ok⟩ := each x List.mem_cons_self
    let batch := V.many .bag requestTy ws
    let part := ("并死",x)::("死袋",batch)::env
    have get : eval lib snap part (v "并死") = .ok x := by rw [v,eval.eq_2];rfl
    have past : eval lib snap part (v "死袋") = .ok batch := by rw [v,eval.eq_2];rfl
    have combined : catPart lib snap env batch x = .ok (.pack .bag requestTy (ws ++ ys)) := by
      rw [catPart,E.cat,eval_at_bin _ past (column get)];rfl
    have sorted := List.mergeSort_perm (ws++ys) (fun a b =>
      decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress))
    obtain ⟨m,final,le,run,post⟩ := ih (fun _ mem => each _ (List.mem_cons_of_mem _ mem))
      ((h.append ok).perm sorted)
    refine ⟨m,final,by rw [List.length_cons];omega,?_,post⟩
    rw [List.foldlM_cons,combined]
    exact run

theorem all_area {arg : E} (rows : eval lib snap env arg = .ok (.many .seq Event.impactT vs))
    (each : ∀ x ∈ vs, AreaPart r g d p item z x) :
    ∃ m ys, m ≤ vs.length ∧ eval lib snap env (Event.allDeaths arg) = .ok (.many .bag requestTy ys) ∧
      Quota r g d p item z m ys := by
  have start : eval lib snap env Death.empty = .ok (.many .bag requestTy []) := by
    rw [Death.empty,E.empty,eval.eq_1];rfl
  rw [Event.allDeaths,eval_at_fold rows start]
  obtain ⟨m,ys,le,run,ok⟩ := fold_area lib snap env each no_quota
  exact ⟨m,ys,by simpa using le,run,ok⟩

theorem real_area (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) (seat : a ∈ who)
    (before : Before root s t n l env gate dest) (frame : Incident.From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (area : (Item.mk key actor).area? = some z) :
    t.now.lookup "moves" = some (.many .seq locT []) ∧
    ∃ m ys, m ≤ (Item.mk key actor).names.length ∧
      t.now.lookup "deathRequests" = some (.many .bag requestTy ys) ∧
      Quota r g d (Received s a) ⟨key,actor⟩ z m ys := by
  have stored := frame.stored init dec line (area_closed z) (.inl rfl) (.inr area)
  have outside : ¬ AreaKey z "HSA.E4" := by
    rintro (h|h)
    · contradiction
    change (none : Option String) = some z at h; contradiction
  have skipped : EmptyOK (AreaStage (Source.view (snapshot s)) z) := by
    intro _ _ _ _ read
    exact path_mono (path:=[.each,.right]) (P:=Steady) (Q:=AreaStage _ z)
      (fun _ ok => .inl ok) (still_empty read)
  obtain ⟨mid,vs,batch,each⟩ := Incident.batch before init stored (.inl rfl) outside skipped (area_accept z _)
  have parts := fun x m => area_column dec init loaded seat before frame line area (each x m)
  have clear := empty_column batch.selected (fun x m => (parts x m).1)
  obtain ⟨m,ys,le,run,ok⟩ := all_area (r:=r) (g:=g) (d:=d) (p:=Received s a)
    (item:=⟨key,actor⟩) (z:=z) batch.selected (fun x mem => (parts x mem).2)
  obtain ⟨_,_,sub,width,_⟩ := frame.people init dec line (area_facts area).1
  have size := Nat.le_trans le batch.width
  rw [width] at size
  have bound := Nat.le_trans size sub.length_le
  rw [List.length_map] at bound
  obtain ⟨_,hi,id⟩ := before.key
  have patch := (choice_data before.actual.mem id hi).2.1
  exact ⟨batch.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨8,rfl⟩) clear,
    m,ys,bound,batch.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩) run,ok⟩

theorem area_alignment (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (before : Before root s t n l env gate dest)
    (moves : t.now.lookup "moves" = some (.many .seq locT [])) (z : String) :
    (Received t a).areaPlot g.p.y z = (Received s a).areaPlot g.p.y z :=
  plot_same (Sites.reachable init.1 (.extend before.prev before.actual.raw) seat (intact_origin dec init))
    (before.board dec init seat).sites (before.totals dec init seat) (before.aligned dec init seat moves) _ _

theorem area_hero (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) (seat : a ∈ who)
    (before : Before root s t n l env gate dest) (frame : Incident.From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (area : (Item.mk key actor).area?.isSome = true)
    (hero : Incident.TargetHero t.now) :
    2 ≤ (Received t a).areaPlot g.p.y ((Item.mk key actor).area?.getD "") := by
  obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp area
  obtain ⟨moves,_,_,_,read,h⟩ := real_area dec init loaded seat before frame line eq
  obtain ⟨j,hit⟩ := hero
  rw [Invariant.items,read] at hit
  rw [eq,area_alignment dec init seat before moves]
  exact h.hero j hit

end Joint.ModuleSupport.Origin.Track
