import Protagonist.ModuleEventAI

/-! 自白不能作为插段被调用，也不产生插段。若某轨存在自白，则
    所有轨都来自该类事件；推进保留轨数，逐一对应合法当事者。 -/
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

variable {w z : Row} {j : Nat} {xs : List V}

def NoWord (k : String) := ¬ Confessor k
def Words (k : String) := k = "" ∨ Confessor k

def Names (g : Input) (xs : List V) :=
  ∀ x ∈ xs, ∃ a, x = V.key "卡" a ∧ host a ∈ g.names

def Width (r : Row) := (Invariant.items r "eventTracks").length

def Paired (g : Input) (r : Row) :=
  Stored NoWord r ∨ (Stored Words r ∧ ∃ xs,
    r.lookup "eventActors" = some (.many .seq cardT xs) ∧ Width r = xs.length ∧ Names g xs)

theorem no_word : NoWord "" := by unfold NoWord Confessor;decide

theorem no_calls : Closed NoWord := by
  have check : ∀ x ∈ calls, x.2 ≠ "MZ.E9" ∧ x.2 ≠ "LL.E8" := by decide
  intro x y h _ yes
  exact yes.elim (check _ h).1 (check _ h).2

theorem no_delegates : Closed Words := by
  have check : ∀ x ∈ calls, x.1 ≠ "" ∧ x.1 ≠ "MZ.E9" ∧ x.1 ≠ "LL.E8" := by decide
  intro x y h yes
  have p := check _ h
  rcases yes with absent|claim
  · exact False.elim (p.1 absent)
  exact False.elim (claim.elim p.2.1 p.2.2)

theorem collect_width {name : String} {src body : E} {u v : Ty}
    (ne : "累计." ++ name ≠ name)
    (get : eval lib snap env src = .ok (.many .seq u xs))
    (read : eval lib snap env (collect name src v body) = .ok out) :
    ∃ ys, out = .many .seq v ys ∧ ys.length = xs.length := by
  rw [collect,flat,eval.eq_8,get] at read
  change (do let z ← eval lib snap env (E.empty .seq v)
             xs.foldlM (iter lib snap env name ((acc name).cat (.one .seq body))) z) = _ at read
  rw [E.empty,eval.eq_1] at read
  obtain ⟨ys,rfl,n⟩ := collect_size (xs:=xs) (u:=v) (lib:=lib) (snap:=snap) (env:=env)
    (body:=body) ne [] read
  exact ⟨_,rfl,by simpa using n⟩

theorem queue_width (old : snap.now.lookup "eventTracks" = some (.many .seq planT xs))
    (ok : eval Round.program.library snap env Event.queue = .ok out) :
    ∃ ys, out = .many .seq planT ys ∧ ys.length = xs.length := by
  obtain ⟨val,_,run⟩ := Bound.call_result actual_links.1 ok
  have slots : eval eventBody snap [("各项",val)] tracksIndex =
      .ok (.many .seq .nat ((List.range xs.length).map V.n)) :=
    Death.eval_at_un .range (show eval eventBody snap [("各项",val)] Event.tracks.size = .ok (.n xs.length)
      from Death.eval_at_un .len (Deal.Evidence.field_now old))
  change eval eventBody snap _ (collect "当事序" tracksIndex planT move) = _ at run
  obtain ⟨ys,rfl,size⟩ := collect_width (by decide) slots run
  exact ⟨_,rfl,by simpa using size⟩

theorem step_width (old : Stored P s.now)
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = Event.address "七段" j) (hi : j < stageCount) :
    Width u.now = Width s.now := by
  obtain ⟨pt,patch,q,pre,_⟩ := choice_data member key hi
  obtain ⟨env,_,bind,_⟩ := executed_event exec
  have hw : ("eventTracks",Event.queue) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  obtain ⟨_,mid,_,write,installed,computed,read⟩ := commit_lookup exec bind hw
  obtain ⟨_,saved,vs,rfl,_⟩ := old
  have frozen : (restrict Round.program.schema n.node.point mid).now.lookup "eventTracks" =
      some (.many .seq planT vs) := by
    rw [pt,restrict,visible_lookup tracks_granted]
    refine ((install_frame installed).2.2 "eventTracks" (.inl ?_)).trans saved
    rw [writes_names (p := Round.program) (n := n.node) (s := snapshot s) (env := env ++ n.env) write,pre]
    simp [Event.saved]
  obtain ⟨ys,rfl,same⟩ := queue_width frozen computed
  rw [Width,Width,Invariant.items,Invariant.items,read,saved]
  exact same

theorem paired_step (old : Paired g s.now)
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = Event.address "七段" j) (hi : j < stageCount) :
    Paired g u.now := by
  rcases old with none|⟨words,xs,actors,size,names⟩
  · exact .inl (advance no_calls none exec member key hi)
  refine .inr ⟨advance no_delegates words exec member key hi,xs,?_,
    (step_width words exec member key hi).trans size,names⟩
  obtain ⟨_,patch,q,pre,_⟩ := choice_data member key hi
  refine (same_field exec ?_).trans actors
  rw [frame,patch,pre];rfl

end Joint.ModuleSupport.Origin.Track
