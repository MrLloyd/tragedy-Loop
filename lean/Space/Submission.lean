import Space.Allocate
namespace Rule.Space

variable {κ υ : Type}

structure Frozen (κ υ : Type) where
  stamp : Nat
  origins : List Nat
  before : Pool κ υ
  requests : Bag κ υ
  deriving DecidableEq, Repr

/-- 同批合并以来源事件号区分，保留同一来源的所有请求。 -/
structure Part (κ υ : Type) where
  source : Nat
  actions : List (Demand κ υ)
  deriving DecidableEq, Repr

def Part.emit (p : Part κ υ) : Bag κ υ :=
  p.actions.map (Req.mk p.source)

def freeze (b : Pool κ υ) (t : Nat) (ps : List (Part κ υ)) : Frozen κ υ :=
  ⟨t,ps.map Part.source,b,ps.flatMap Part.emit⟩

theorem freeze_sources (b : Pool κ υ) (t : Nat) (ps : List (Part κ υ)) :
    ∀ r ∈ (freeze b t ps).requests, r.src ∈ (freeze b t ps).origins := by
  intro r hr
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  exact List.mem_map_of_mem hp

variable [DecidableEq κ] [DecidableEq υ]

def agree (a b : Req κ υ) : Bool :=
  match a.action,b.action with
  | .put k v,.put j w => k != j || v == w
  | _,_ => true

def compatible (rs : Bag κ υ) : Bool :=
  rs.all fun a => rs.all (agree a)

theorem compatible_iff (rs : Bag κ υ) :
    compatible rs ↔ ∀ a ∈ rs, ∀ b ∈ rs, agree a b := by
  simp [compatible]

def submit (p : Plan) (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ) : Result (Pool κ υ) :=
  if f.stamp ∈ used then .error "提交号已使用"
  else if f.before ≠ b then .error "冻结池已变化"
  else if !b.wellFormed then .error "冻结池声明错误"
  else if ¬f.origins.Nodup then .error "来源重复"
  else if !f.requests.all (fun r => f.origins.contains r.src && b.admits r) then .error "请求越界"
  else if !compatible f.requests then .error "同键异值"
  else do
    let newCells ← calculate p b f.requests
    return {b with cells := newCells,slots := b.slots.map (write f.requests)}

def transact (p : Plan) (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ) :
    Result (List Nat × Pool κ υ) := do
  let next ← submit p used b f
  return (f.stamp :: used,next)

/-- 只提结构、指定和算术条件，不含执行成功的假设。 -/
structure Ready (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ) : Prop where
  fresh : f.stamp ∉ used
  frozen : f.before = b
  valid : b.wellFormed
  distinct : f.origins.Nodup
  bound : ∀ r ∈ f.requests, r.src ∈ f.origins ∧ b.admits r
  single : ∀ a ∈ f.requests, ∀ z ∈ f.requests, agree a z
  supply : Supply b f.requests

theorem submit_progress (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ)
    (h : Ready used b f) :
    submit allocation used b f = .ok (result b f.requests) := by
  have bound : f.requests.all (fun r => f.origins.contains r.src && b.admits r) := by
    simpa using h.bound
  have ok := (compatible_iff f.requests).mpr h.single
  have computation := (calculate_iff b f.requests _).mpr ⟨h.supply,rfl⟩
  simp only [submit,h.fresh,if_false,h.frozen,ne_eq,not_true_eq_false,h.valid,h.distinct,
    bound,ok,computation,Bool.not_true,Bool.false_eq_true,Bind.bind,Except.bind,Pure.pure,
    Except.pure,result]

theorem submit_iff (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ) (next : Pool κ υ) :
    submit allocation used b f = .ok next ↔ Ready used b f ∧ next = result b f.requests := by
  constructor
  · intro h
    have run := h
    unfold submit at run
    split at run
    · contradiction
    rename_i fresh
    split at run
    · contradiction
    rename_i frozen
    split at run
    · contradiction
    rename_i valid
    split at run
    · contradiction
    rename_i distinct
    split at run
    · contradiction
    rename_i bound
    split at run
    · contradiction
    rename_i single
    cases computation : calculate allocation b f.requests with
    | error err => simp [computation,Bind.bind,Except.bind] at run
    | ok xs =>
      have ready : Ready used b f :=
        ⟨fresh,by simpa using frozen,by simpa using valid,by simpa using distinct,
          by simpa using bound,(compatible_iff _).mp (by simpa using single),
          ((calculate_iff _ _ _).mp computation).1⟩
      exact ⟨ready,Except.ok.inj (h.symm.trans (submit_progress _ _ _ ready))⟩
  · rintro ⟨ready,rfl⟩
    exact submit_progress _ _ _ ready

theorem frozen_progress (used : List Nat) (b : Pool κ υ) (t : Nat) (ps : List (Part κ υ))
    (fresh : t ∉ used) (valid : b.wellFormed) (distinct : (ps.map Part.source).Nodup)
    (legal : ∀ r ∈ ps.flatMap Part.emit, b.admits r)
    (moves : compatible (ps.flatMap Part.emit)) (supply : Supply b (ps.flatMap Part.emit)) :
    transact allocation used b (freeze b t ps) = .ok (t::used,result b (ps.flatMap Part.emit)) := by
  have ready : Ready used b (freeze b t ps) :=
    ⟨fresh,rfl,valid,distinct,fun r hr => ⟨freeze_sources b t ps r hr,legal r hr⟩,
      (compatible_iff _).mp moves,supply⟩
  rw [transact,submit_progress _ _ _ ready]
  rfl

theorem replay_rejected (p : Plan) (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ) :
    submit p (f.stamp::used) b f = .error "提交号已使用" := by
  simp [submit,MonadExceptOf.throw,Except.error]

end Rule.Space
