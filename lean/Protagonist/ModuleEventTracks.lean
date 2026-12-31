import Protagonist.ModuleEventOpening

/-! 一条段轨可有两次同一剧本事件，另有实际资料许可的插段。
    在任意合法单轨求值下，满足调用封闭的键集在推进后仍成立。 -/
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

def Local (m : String) (k : String) := k = "" ∨ k ∈ (directory m).map (·.2.1)

def Closed (P : String → Prop) := ∀ a b, (a,b) ∈ calls → P a → P b

def OnPlan (P : String → Prop) (xs : Schedule) := ∀ x ∈ xs, P x.1
def OnCell (P : String → Prop) (v : V) := ∃ xs, v = planV xs ∧ OnPlan P xs
def OnRows (P : String → Prop) (v : V) :=
  ∃ ys, v = .many .seq planT ys ∧ ∀ y ∈ ys, OnCell P y
def Stored (P : String → Prop) (r : Row) :=
  ∃ v, r.lookup "eventTracks" = some v ∧ OnRows P v

theorem calls_local (m : String) : Closed (Local m) := by
  have table : incidentRows.all (fun row => calls.all fun pair =>
      row.2.1 != pair.1 || ((directory row.1).map (·.2.1)).contains pair.2) = true := by decide +kernel
  intro a b hit seen
  rcases seen with rfl|found
  · have bad : "" ∈ callSources := List.mem_map.mpr ⟨_,hit,rfl⟩
    exact False.elim ((by decide : "" ∉ callSources) bad)
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp found
  obtain ⟨inside,mode⟩ := List.mem_filter.mp mem
  have actual := List.all_eq_true.mp (List.all_eq_true.mp table _ inside) _ hit
  have eq := beq_iff_eq.mp mode
  right
  simpa [eq] using actual

theorem on_query (found : P k) : OnPlan P (Rule.Event.query k) := by
  intro x mem
  rcases result_origin k catalogue [] with empty|⟨row,_,key,same⟩
  · rw [Rule.Event.query,empty] at mem;contradiction
  rw [Rule.Event.query,same] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact key.symm ▸ found

theorem OnPlan.advance {xs ys : Schedule} (old : OnPlan P xs)
    (closed : Closed P) (edge : Advance xs ys) : OnPlan P ys := by
  cases edge with
  | idle => exact old
  | next a as => exact fun x m => old x (List.mem_cons_of_mem _ m)
  | @delegated a row as hit _ =>
    intro x m
    rcases List.mem_append.mp m with new|prev
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
      exact closed _ _ hit (old a List.mem_cons_self)
    · exact old x (List.mem_cons_of_mem _ prev)

theorem single_step {xs : Schedule} {tag : V} (old : OnPlan P xs) (closed : Closed P)
    (run : eval singleBody snap [("轨",.pair (planV xs) tag)] advanceOne.body = .ok out) :
    OnCell P out := by
  let test := (calls.map callRow).contains (.pair (codeV (firstKey xs)) tag)
  have active : eval singleBody snap [("轨",.pair (planV xs) tag)] invocation = .ok (.b test) := by
    cases xs <;>
      simp only [invocation,E.has,E.pair,E.first,E.second,E.n,missing,event,E.key,head,Casting.get,
        nth,v,eval] <;> rfl
  cases ok : test with
  | true =>
    obtain ⟨p,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp ok)
    have h : tag = routeV (some p.2) := (V.pair.inj eq).2.symm
    subst tag
    exact ⟨_,Except.ok.inj (run.symm.trans (advance_exact snap xs (some p.2) actual_links.2.2.1)),
      old.advance closed advance_relation⟩
  | false =>
    let ctx := [("轨",V.pair (planV xs) tag)]
    let extra := E.cond invocation (plan (Casting.get (v "轨").second missing)) noPlan
    have empty : eval singleBody snap ctx extra = .ok (planV []) := by
      unfold extra
      rw [Death.eval_cond active,ok]
      change eval singleBody snap ctx noPlan = _
      rw [noPlan,E.empty,eval.eq_1];rfl
    change eval singleBody snap ctx (E.bin .append extra _) = _ at run
    have same := Death.eval_at_bin .append empty (pending_raw singleBody snap xs tag)
    exact ⟨xs.tail, Except.ok.inj (run.symm.trans same),fun x mem => old x (List.mem_of_mem_tail mem)⟩

end Joint.ModuleSupport.Origin.Track
