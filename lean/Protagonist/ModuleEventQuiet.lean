import Protagonist.ModuleEventStill

/-! 对整个参数序列归纳，逐列得到真实合并结果，未假定单当事者。
    冻结见证同时确定 310 实际请求，以及 311 需要读取的原批。 -/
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

theorem constant_fold {name acc : String} {init body : E}
    (rows : eval lib snap env expr = .ok (.many .seq tpe vs))
    (empty : eval lib snap env init = .ok x)
    (step : ∀ v ∈ vs, eval lib snap ((name,v)::(acc,x)::env) body = .ok x) :
    eval lib snap env (.fold name acc expr init body) = .ok x := by
  rw [Death.eval_at_fold rows empty]
  clear rows
  induction vs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldlM_cons,step y List.mem_cons_self]
    exact ih (fun z m => step z (List.mem_cons_of_mem _ m))

theorem empty_column (rows : eval lib snap env expr = .ok (.many .seq impactT vs))
    (steady : ∀ x ∈ vs, Column x j (.many .seq tpe [])) :
    eval lib snap env (Event.projectAll expr j tpe) = .ok (.many .seq tpe []) := by
  unfold Event.projectAll flat
  apply constant_fold rows (by rw [E.empty,eval.eq_1];rfl)
  intro x mem
  let args := ("并项",x)::("累计." ++ "并项",V.many .seq tpe [])::env
  have read : eval lib snap args (v "并项") = .ok x := by rw [v,eval.eq_2];rfl
  have zero : eval lib snap args (acc "并项") = .ok (.many .seq tpe []) := by
    rw [acc,v,eval.eq_2];rfl
  rw [E.cat,Death.eval_at_bin _ zero (steady x mem read)];simp [Binary.apply,V.pack,arrange]

theorem no_kills (rows : eval lib snap env expr = .ok (.many .seq impactT vs))
    (steady : ∀ x ∈ vs, Steady x) :
    eval lib snap env (Event.allDeaths expr) = .ok (.many .bag Death.requestTy []) := by
  unfold Event.allDeaths
  apply constant_fold rows (by rw [Death.empty,E.empty,eval.eq_1];rfl)
  intro x mem
  let args := ("并死",x)::("死袋",V.many .bag Death.requestTy [])::env
  have read : eval lib snap args (v "并死") = .ok x := by rw [v,eval.eq_2];rfl
  have zero : eval lib snap args (v "死袋") = .ok (.many .bag Death.requestTy []) := by
    rw [v,eval.eq_2];rfl
  rw [E.cat,Death.eval_at_bin _ zero ((steady x mem).deaths read)];simp [Binary.apply,V.pack,arrange]

theorem no_gain (rows : eval lib snap env Event.batch = .ok (.many .seq impactT vs))
    (steady : ∀ x ∈ vs, Steady x) : eval lib snap env Event.totalGain = .ok (.n 0) := by
  unfold Event.totalGain
  apply constant_fold rows (by rw [E.n,eval.eq_1];rfl)
  intro x mem
  let args := ("增槽",x)::("实增",V.n 0)::env
  have read : eval lib snap args (v "增槽") = .ok x := by rw [v,eval.eq_2];rfl
  have zero : eval lib snap args (v "实增") = .ok (.n 0) := by rw [v,eval.eq_2];rfl
  exact Death.eval_at_bin .add zero ((steady x mem).meter read)

theorem Before.requests (h : Before root s t n l env gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (froze : Delta.KeyImpact.Frozen t p) :
    t.now.lookup "moves" = some (.many .seq locT []) ∧
    t.now.lookup "deathRequests" = some (.many .bag Death.requestTy []) := by
  obtain ⟨mid,vs,f⟩ := h.steady dec init froze
  obtain ⟨j,hi,key⟩ := h.key
  have patch := (choice_data h.actual.mem key hi).2.1
  have empty := empty_column f.2.1 (fun x hit => (f.2.2.2 _ hit).moves)
  have dead := no_kills f.2.1 f.2.2.2
  exact ⟨f.lookup h (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨8,rfl⟩) empty,
    f.lookup h (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩) dead⟩

end Joint.ModuleSupport.Origin.Track
