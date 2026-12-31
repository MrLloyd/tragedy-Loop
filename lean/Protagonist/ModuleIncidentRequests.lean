import Protagonist.ModuleIncidentAdjacency
import Protagonist.ModuleIncidentHounds

/-! 反查事件正文里的主人公死亡。非 WM 没有追猎日，故只能由当前事件的 311 同次真实请求产生。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Agree Rule.Source Rule.Event

theorem hero_path (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) (kind : r.kind = "主人公死亡") (other : z.m ≠ "WM") :
    ∃ y u prev lbl en gate dest, Track.Before root y u prev lbl en gate dest ∧
      From301 d root v.seat e y ∧ TargetHero u.now ∧ v.seat ∈ who ∧ Reach program y t ∧
      ∃ row ∈ e.body, row.index ≤ r.index ∧ row.prior = Received u v.seat := by
  obtain ⟨s,u,n,l,ms,pre,act,pos,rest,seat,f,prior⟩ := rewind_initial init dec reach mem inside
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 pre act.norm act.lab act.sent
  have allowed := (Tagged.receipt init.1 pre h pos (by
    rw [Action.relevant,show r.msg.1 = "主人公死亡" from kind]; rfl)).1
  rw [kind] at allowed
  have points : ∀ p ∈ points, Tagged.allowed p "主人公死亡" = true → p = 311 ∨ p = 42 :=
    by decide +kernel
  rcases points _ (f.point init.1 (intact_origin dec init) act) allowed with pt|pt
  · have hit := target_hero dec init pre act h pos kind (Track.submit_cases h.node pt).1.1.2
    obtain ⟨y,prev,lbl,en,gate,dest,before,stage⟩ := f.before311 init dec act pt
    exact ⟨_,_,_,_,_,_,_,before,stage,hit,seat,
      extend_reach (.extend (.extend .initial before.actual.raw) act.edge) rest,prior pt⟩
  have node := Track.hero_node h.node pt
  have pc := pc_key init.1 pre act.norm
  rw [node] at pc
  exact False.elim (spared dec init other pre
    (target_hero dec init pre act h pos kind (by rw [node];decide +kernel)) pc)

theorem hero_at (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) (kind : r.kind = "主人公死亡") (other : z.m ≠ "WM") :
    ∃ y u prev lbl en gate dest, Track.Before root y u prev lbl en gate dest ∧
      From301 d root v.seat e y ∧ TargetHero u.now ∧ v.seat ∈ who ∧
      ∃ row ∈ e.body, row.index ≤ r.index ∧ row.prior = Received u v.seat := by
  obtain ⟨_,_,_,_,_,_,_,before,f,hit,seat,_,row⟩ := hero_path dec init reach mem inside kind other
  exact ⟨_,_,_,_,_,_,_,before,f,hit,seat,row⟩

theorem hero_source (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (notice : e.has "主人公死亡" = true) (other : z.m ≠ "WM") :
    ∃ y u prev lbl en gate dest, Track.Before root y u prev lbl en gate dest ∧
      From301 d root v.seat e y ∧ TargetHero u.now := by
  obtain ⟨r,inside,tag⟩ := List.any_eq_true.mp notice
  obtain ⟨_,_,_,_,_,_,_,before,stage,hit,_⟩ :=
    hero_at dec init reach mem inside (beq_iff_eq.mp tag) other
  exact ⟨_,_,_,_,_,_,_,before,stage,hit⟩

def directLoss : List String := ["MZ.E3","HSA.E5","AHR.E3","AHR.E4","LL.E11"]

def NoLoss (k : String) :=
  k ∉ directLoss ∧ k ≠ "WM.E7" ∧ (Item.mk k "").area? = none

theorem closed_loss : Track.Closed NoLoss := by
  have ok : ∀ x ∈ Event.calls, x.2 ∉ directLoss ∧ x.2 ≠ "WM.E7" ∧ (Item.mk x.2 "").area? = none :=
    by decide +kernel
  intro x y here _
  exact ok _ here

def requestPath : List Way := [.right,.right,.right,.left,.each,.right]
def realOnly (x : V) := x ≠ V.null cardT
def rightOnly := InPath realOnly requestPath

def realLeaf : E → List Way → Bool
  | .un .just _, [] => true
  | _, _ => false

theorem inspect_real {expr : E} {ds val}
    (check : inspect realLeaf expr ds = true)
    (evaled : eval lib snap env expr = .ok val) : InPath realOnly ds val := by
  apply inspect_ok (valid:=fun _ => True) _ _ check trivial evaled
  · intros;trivial
  intro env _ x path tag val read
  unfold realLeaf at tag
  split at tag <;> try contradiction
  rw [eval.eq_4] at read
  obtain ⟨_,_,result⟩ := ok_bind read;cases result
  intro eq;cases eq

def silentRecipe (b : Recipe) := b.keys.all fun k =>
  directLoss.contains k || k == "WM.E7" || (Item.mk k "").area?.isSome ||
    b.formulae.all fun f => match f.body with
      | .bind _ e _ => inspect realLeaf e (.each :: .right :: requestPath)
      | _ => false

theorem all_recipes : recipes.all silentRecipe = true := by decide +kernel

theorem event_real (snap : Snapshot) : Track.Accepted NoLoss snap rightOnly := by
  intro b inside k mem allowed f part tail body i _ _ eq result run
  have node := List.all_eq_true.mp (List.all_eq_true.mp all_recipes _ inside) _ mem
  simp only [allowed.2.2,Option.isSome_none,Bool.or_false,
    show directLoss.contains k = false by simp [allowed.1],
    beq_eq_false_iff_ne.mpr allowed.2.1,Bool.false_or] at node
  have accepted := List.all_eq_true.mp node _ part
  rw [eq] at accepted
  exact inspect_real accepted run

variable {gate : E} {dest : Machine.Exit}

theorem requests_of {P : V → Prop} {ds : List Way} {expr : E} {out : V}
    (ok : ∀ v, eval lib snap env expr = .ok v →
      InPath P (.each :: .right :: .right :: .right :: .left :: .each :: ds) v)
    (run : eval lib snap env (Event.allDeaths expr) = .ok out) :
    InPath P (.each :: ds) out := by
  rw [Event.allDeaths,eval.eq_8] at run
  obtain ⟨v,source,rest⟩ := ok_bind run
  have before := ok v source
  split at rest <;> try contradiction
  rw [Death.empty,E.empty,eval.eq_1] at rest
  refine accumulates (InPath P (.each :: ds)) ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,h⟩
    cases eq;contradiction
  intro prev y z m previous step x here
  rcases Agree.from_cat step here with ⟨_,e,h⟩|⟨_,e,h⟩
  · simp [Rule.Casting.v,eval.eq_2,List.lookup_cons,need] at e
    cases e
    exact previous x h
  · have tag := before y ⟨_,_,_,rfl,m⟩
    refine unleft (ds:=.each :: ds) (P:=P) ?_ e _ h
    intro val read
    apply after_columns _ read
    intro v found
    rw [Rule.Casting.v,eval.eq_2] at found;cases found
    exact tag

theorem loads (before : Track.Before root s t n l env gate dest) :
    ∃ mid xs, eval program.library (Source.view mid) (env ++ n.env)
        Event.chosenItems = .ok xs ∧ t.now.lookup "eventBatch" = some xs ∧
      ∃ bag, eval program.library (Source.view mid) (env ++ n.env)
        (Event.allDeaths Event.chosenItems) = .ok bag ∧ t.now.lookup "deathRequests" = some bag := by
  obtain ⟨j,hi,key⟩ := before.key
  have patch := (choice_data before.actual.mem key hi).2.1
  have atBatch : ("eventBatch",Event.chosenItems) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_cons_self ..
  have atDeaths : ("deathRequests",Event.allDeaths Event.chosenItems) ∈ n.node.effect.patch := by
    rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩
  obtain ⟨_,_,_,prep,w,read,saved⟩ := commit_lookup before.actual.run before.actual.bound atBatch
  obtain ⟨_,_,_,prep',w',run,held⟩ := commit_lookup before.actual.run before.actual.bound atDeaths
  cases Except.ok.inj (prep.symm.trans prep')
  cases Except.ok.inj (w.symm.trans w')
  rw [Source.actual_view before.actual.mem] at read run
  exact ⟨_,_,read,saved,_,run,held⟩

theorem prepare_only (before : Track.Before root s t n l env gate dest)
    (held : Track.Stored NoLoss s.now) : ¬TargetHero t.now := by
  obtain ⟨j,hi,key⟩ := before.key
  have only : Track.Batch rightOnly t.now := by
    refine Track.selected before.actual.run before.actual.mem key hi held
      ⟨by decide,by decide,rfl⟩ ?_ (event_real _) ?_
    · intro lib snap env out run
      exact inspect_real (ds:= .each :: .right :: requestPath) (by decide +kernel) run
    intro env out run
    exact inspect_real (ds:= .right :: requestPath) (by decide +kernel) run
  obtain ⟨_,_,read,saved,bag,run,look⟩ := loads before
  obtain ⟨_,yes,each⟩ := only
  rw [saved] at yes;cases yes
  have ok := requests_of (P:=realOnly) (ds:=[.right]) (fun v found => by
    cases Except.ok.inj (read.symm.trans found)
    exact each) run
  rintro ⟨i,mem⟩
  rw [Invariant.items,look] at mem
  cases bag <;> try contradiction
  exact ok _ ⟨_,_,_,rfl,mem⟩ _ _ rfl rfl

theorem hero_kind (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (notice : e.has "主人公死亡" = true) (other : z.m ≠ "WM") :
    e.announced = true ∧ actor ≠ "黑猫" ∧ ((Item.mk key actor).area? = none → key ∈ directLoss) := by
  obtain ⟨s,u,_,_,_,_,_,before,f,hit⟩ := hero_source dec init reach mem notice other
  have blank : NoLoss "" := ⟨by decide,by decide,rfl⟩
  have no := fun held => prepare_only before held hit
  refine ⟨f.announced init dec line before.actual.pc before.chosen,?_,?_⟩
  · intro eq
    subst actor
    exact no (f.black init dec line closed_loss blank)
  intro localKey
  have direct : key ≠ "WM.E7" := by
    have check : ∀ x ∈ incidentRows, x.2.1 = "WM.E7" → x.1 = "WM" := by decide +kernel
    obtain ⟨_,valid⟩ := Incident.listed dec line
    exact fun eq => other (check _ valid eq)
  exact Classical.byContradiction fun noKey =>
    no (f.stored init dec line closed_loss blank ⟨noKey,direct,localKey⟩)

end Joint.ModuleSupport.Origin.Incident
